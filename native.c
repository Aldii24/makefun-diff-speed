#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <node_api.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include "engine.h"
#include "layout.h"

struct w2c_env { wasm_rt_memory_t memory; };
wasm_rt_memory_t *w2c_env_mem(struct w2c_env *env) { return &env->memory; }

typedef struct { const uint8_t *bytes; uint32_t pos, size; } json_cursor;
static void spaces(json_cursor *c) {
  while (c->pos < c->size) {
    unsigned b = c->bytes[c->pos];
    if (b != ' ' && b != '\n' && b != '\r' && b != '\t') break;
    ++c->pos;
  }
}
static bool take(json_cursor *c, char token) {
  spaces(c);
  if (c->pos == c->size || c->bytes[c->pos] != token) return false;
  ++c->pos;
  return true;
}
static bool field(json_cursor *c, const char *name, size_t n) {
  if (!take(c, '"') || n + 1 > c->size - c->pos ||
      memcmp(c->bytes + c->pos, name, n) || c->bytes[c->pos+n] != '"') return false;
  c->pos += n + 1;
  return take(c, ':');
}
static bool skip_string(json_cursor *c) {
  if (!take(c, '"')) return false;
  while (c->pos < c->size) {
    unsigned b = c->bytes[c->pos++];
    if (b == '"') return true;
    if (b == '\\') { if (c->pos == c->size) return false; ++c->pos; }
  }
  return false;
}
static bool write_all(int fd, const uint8_t *base, size_t length) {
  while (length) {
    ssize_t n = write(fd, base, length);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) return false;
    base += n; length -= (size_t)n;
  }
  return true;
}
#include "scan.h"
#include "patch.h"
#include <cpuid.h>
static bool can_scan(void) {
  unsigned a,b,c,d;
  if (!__get_cpuid(1,&a,&b,&c,&d) || (c & (bit_SSE4_2|bit_OSXSAVE|bit_AVX)) != (bit_SSE4_2|bit_OSXSAVE|bit_AVX)) return false;
  unsigned lo,hi;
  __asm__("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
  return (lo & 6) == 6 && __get_cpuid_count(7,0,&a,&b,&c,&d) && (b & bit_AVX2);
}
static bool solve(w2c_engine *e, uint8_t *mem, uint32_t size, int fd) {
  json_cursor c = { mem + RAW, 0, size };

  uint32_t *ctx = (uint32_t *)(mem + CTX);
  if (!take(&c, '[')) return false;
  bool first = true;
  while (!take(&c, ']')) {
    if ((!first && !take(&c, ',')) || !take(&c, '{') ||
        !field(&c,"id",2) || !skip_string(&c) || !take(&c, ',') ||
        !field(&c,"input",5) || !take(&c, '{') || !field(&c,"old",3)) return false;
    spaces(&c);
    memcpy(ctx, context, sizeof(context));
    unsigned n, m;
    bool old_bare, new_bare;
    uint32_t *a = (uint32_t *)(mem+START_A), *b = (uint32_t *)(mem+START_B);
    uint32_t *ht=(uint32_t *)(mem+WORK);
    uint16_t *old_ids=(uint16_t *)(mem+IDS_A), *new_ids=(uint16_t *)(mem+IDS_B);
    line_info *counts=(line_info *)(mem+ID_META);
    if (!split_lines(&c,a,&n,&old_bare,ht,old_ids,counts) || !take(&c, ',') || !field(&c,"new",3)) return false;
    ctx[6]=n;
    if (!scan_new(&c,ht,a,b,old_ids,new_ids,counts,n,old_bare,&m,&new_bare) ||
        !take(&c, '}') || !take(&c, '}')) return false;
    int32_t length = patch(e, mem, n, m, old_bare, new_bare);
    if (length < 0 || length > OUT_CAP-2) return false;
    mem[OUTPUT] = first ? '[' : ',';
    if (!write_all(fd, mem+OUTPUT, (size_t)length+1)) return false;
    first = false;
  }
  spaces(&c);
  return c.pos == size && (first ? write_all(fd,(const uint8_t*)"[]",2)
                                 : write_all(fd,(const uint8_t*)"]",1));
}
static bool run_files(const char *input, const char *output) {
  int in = open(input, O_RDONLY);
  if (in < 0) return false;
  struct stat st;
  if (fstat(in, &st) || !S_ISREG(st.st_mode) || st.st_size < 2 || st.st_size > (64u<<20)) {
    close(in); return false;
  }
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  if (RAW % page != 0) { close(in); return false; }
  size_t file_pages = ((size_t)st.st_size + page-1) / page * page;
  size_t total = RAW + file_pages + page;
  uint8_t *arena = mmap(NULL, total, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
  if (arena == MAP_FAILED) { close(in); return false; }
  // Replace only the input slice of the mapping we just reserved.
  void *mapped = mmap(arena + RAW, file_pages, PROT_READ, MAP_PRIVATE|MAP_FIXED, in, 0);
  close(in);
  bool ok = false;
  if (mapped != MAP_FAILED) {
    int out = open(output, O_WRONLY|O_CREAT|O_TRUNC, 0666);
    if (out >= 0) {
      struct w2c_env env = {0};
      env.memory.data = arena; env.memory.size = total;
      w2c_engine engine = { .w2c_env_mem = &env.memory };
      ok = solve(&engine, arena, (uint32_t)st.st_size, out);
      if (close(out)) ok = false;
    }
  }
  munmap(arena,total);
  return ok;
}
static napi_value run(napi_env env, napi_callback_info info) {
  napi_value argv[2], result;
  size_t argc = 2;
  char input[PATH_MAX], output[PATH_MAX];
  size_t ni = 0, no = 0;
  bool ok = napi_get_cb_info(env, info, &argc, argv, NULL, NULL) == napi_ok && argc == 2 &&
    napi_get_value_string_utf8(env, argv[0], input, sizeof(input), &ni) == napi_ok && ni < sizeof(input)-1 &&
    napi_get_value_string_utf8(env, argv[1], output, sizeof(output), &no) == napi_ok && no < sizeof(output)-1 &&
    can_scan() && run_files(input, output);
  napi_get_boolean(env, ok, &result);
  return result;
}
static bool file_path(char *out,const char *setting,const char *base,const char *file) {
  const char *dir=getenv(setting);
  if(!dir)dir=base;
  size_t n=strlen(dir),f=strlen(file);
  if(n+f+1>=PATH_MAX)return false;
  memcpy(out,dir,n);
  out[n]='/';
  memcpy(out+n+1,file,f+1);
  return true;
}
static napi_value run_default(napi_env env,napi_callback_info info) {
  char input[PATH_MAX], output[PATH_MAX];
  bool ok=can_scan() && file_path(input,"MAKEFUN_INPUT_DIR","/input","cases.json")
    && file_path(output,"MAKEFUN_OUTPUT_DIR","/output","answers.json") && run_files(input,output);
  napi_value result;
  napi_get_boolean(env,ok,&result);
  return result;
}
NAPI_MODULE_INIT() {
  napi_value fn;
  napi_create_function(env, "run", NAPI_AUTO_LENGTH, run, NULL, &fn);
  napi_value from_env;
  napi_create_function(env,"main",NAPI_AUTO_LENGTH,run_default,NULL,&from_env);
  napi_set_named_property(env,fn,"main",from_env);
  return fn;
}
