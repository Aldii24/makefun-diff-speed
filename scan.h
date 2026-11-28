// The fast scanner accepts canonical ASCII JSON strings using LF and CR escapes.
// Other encodings return to the portable decoder. Every hash hit is verified.
#include <immintrin.h>
typedef struct { uint32_t old_info, new_info; } line_info;
#define SCANNER __attribute__((target("avx2,sse4.2,crc32")))
static SCANNER inline uint32_t line_hash(const uint8_t *p, unsigned len) {
  uint64_t a, b;
  memcpy(&a,p,8);
  if (len < 8) return _mm_crc32_u64(len, a & (UINT64_MAX >> ((8-len)*8)));
  memcpy(&b,p+len-8,8);
  return _mm_crc32_u64(_mm_crc32_u64(len,a),b);
}
static SCANNER inline bool same(const uint8_t *raw, const uint32_t *start, unsigned idx,
                                const uint8_t *p, unsigned len) {
  return start[idx+1]-start[idx] == len && memcmp(raw+start[idx],p,len)==0;
}
static SCANNER inline void index_old_line(const uint8_t *raw, uint32_t *ht, const uint32_t *starts,
                                        uint16_t *ids, line_info *counts, unsigned i) {
  unsigned len=starts[i+1]-starts[i];
  const uint8_t *p=raw+starts[i];
  uint32_t h=line_hash(p,len), tag=h&0xffff0000u;
  for(unsigned slot=h&65535;;slot=(slot+1)&65535) {
    uint32_t x=ht[slot];
    if(!x) {
      unsigned id=i+1;
      ht[slot]=tag|id; ids[i]=id; counts[id]=(line_info){(i<<16)|1,0};
      return;
    }
    unsigned id=x&65535;
    if((x&0xffff0000u)==tag && same(raw,starts,id-1,p,len)) {
      ids[i]=id; ++counts[id].old_info;
      return;
    }
  }
}
static SCANNER bool split_lines(json_cursor *c, uint32_t *starts, uint32_t *count, bool *bare, uint32_t *ht, uint16_t *ids, line_info *counts) {
  if (!take(c, '"')) return false;
  unsigned i = c->pos, n = 0;
  memset(ht,0,65536*sizeof(*ht));
  starts[0] = i;
  const __m256i slash = _mm256_set1_epi8('\\'), quote = _mm256_set1_epi8('"');
  const __m256i lo = _mm256_set1_epi8(32);
  while (i < c->size) {
    // The arena includes a zero-padded page beyond the logical file end.
    const __m256i block = _mm256_loadu_si256((const __m256i *)(c->bytes+i));
    const __m256i events = _mm256_or_si256(_mm256_cmpeq_epi8(block,slash),
      _mm256_or_si256(_mm256_cmpeq_epi8(block,quote), _mm256_cmpgt_epi8(lo,block)));
    unsigned mask = (unsigned)_mm256_movemask_epi8(events);
    while (mask) {
      unsigned bit = __builtin_ctz(mask);
      unsigned pos = i+bit;
      if (pos >= c->size) return false;
      unsigned ch = c->bytes[pos];
      if (ch == '"') {
        *bare = starts[n] != pos;
        if (*bare) { if (n >= SLOTS) return false; starts[n+1] = pos; index_old_line(c->bytes,ht,starts,ids,counts,n++); }
        *count = n; c->pos = pos+1; return true;
      }
      if (ch != '\\' || pos+1 >= c->size) return false;
      unsigned esc = c->bytes[pos+1];
      if (esc == 'n') { if (n >= SLOTS) return false; starts[n+1] = pos+2; index_old_line(c->bytes,ht,starts,ids,counts,n++); }
      else if (esc != 'r') return false;
      mask &= mask-1;
    }
    i += 32;
  }
  return false;
}
// Transfer runs of equal, already-indexed lines directly from the old text.
// When a run breaks, look up the next entire line and resynchronize at a unique hit.
static SCANNER inline unsigned equal_prefix(const uint8_t *a,const uint8_t *b,unsigned limit) {
  unsigned i=0;
  for (;i+32<=limit;i+=32) {
    __m256i x=_mm256_loadu_si256((const __m256i*)(a+i)), y=_mm256_loadu_si256((const __m256i*)(b+i));
    unsigned neq=~(unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x,y));
    if (neq) return i+__builtin_ctz(neq);
  }
  while (i<limit && a[i]==b[i]) ++i;
  return i;
}
static SCANNER inline bool next_line(json_cursor *c,unsigned *end,bool *closing) {
  const __m256i slash=_mm256_set1_epi8('\\'), quote=_mm256_set1_epi8('"'), lo=_mm256_set1_epi8(32);
  for(unsigned i=c->pos;i<c->size;i+=32) {
    __m256i v=_mm256_loadu_si256((const __m256i*)(c->bytes+i));
    unsigned mask=_mm256_movemask_epi8(_mm256_or_si256(_mm256_cmpeq_epi8(v, slash),
         _mm256_or_si256(_mm256_cmpeq_epi8(v, quote),_mm256_cmpgt_epi8(lo,v))));
    while(mask) {
      unsigned j=i+__builtin_ctz(mask);
      if (j>=c->size) return false;
      unsigned ch=c->bytes[j];
      if (ch=='"') { *end=j; *closing=true; c->pos=j+1; return true; }
      if(ch!='\\' || j+1>=c->size) return false;
      if(c->bytes[j+1]=='n') { *end=j+2; *closing=false; c->pos=j+2; return true; }
      if(c->bytes[j+1]!='r')return false;
      mask&=mask-1;
    }
  }
  return false;
}
static SCANNER bool scan_new(json_cursor *c,uint32_t *ht,const uint32_t *sa,uint32_t *sb,
                             const uint16_t *a,uint16_t *b,line_info *meta,unsigned n,bool old_bare,
                             unsigned *count,bool *bare) {
  if(!take(c,'"'))return false;
  const uint8_t *raw=c->bytes;
  unsigned j=0, hint=0, terminated=n-(old_bare?1:0);
  sb[0]=c->pos;
  for (;;) {
    if(hint<terminated) {
      unsigned left=sa[terminated]-sa[hint], available=c->size-c->pos;
      unsigned start=sa[hint], offset=c->pos-start;
      unsigned end=start+equal_prefix(raw+start,raw+c->pos,left<available?left:available);
      while(hint<terminated && sa[hint+1]<=end) {
        if(j>=SLOTS)return false;
        unsigned id=a[hint++]; b[j]=id;
        meta[id].new_info=(j<<16)|((meta[id].new_info&65535)+1);
        sb[++j]=sa[hint]+offset;
      }
      c->pos=sb[j];
    }
    unsigned start=c->pos, end; bool closing;
    if(!next_line(c,&end,&closing))return false;
    unsigned len=end-start;
    if(!len && closing){*count=j;*bare=false;return true;}
    if(j>=SLOTS)return false;
    const uint8_t *p=raw+start;
    unsigned id=65535;
    uint32_t h=line_hash(p,len),tag=h&0xffff0000u;
    for(unsigned slot=h&65535;ht[slot];slot=(slot+1)&65535) {
      uint32_t x=ht[slot];
      unsigned candidate=x&65535;
      if((x&0xffff0000u)==tag && same(raw,sa,candidate-1,p,len)){
        id=candidate;
        if((meta[id].old_info&65535)==1)hint=(meta[id].old_info>>16)+1;
        break;
      }
    }
    if(id!=65535)meta[id].new_info=(j<<16)|((meta[id].new_info&65535)+1);
    b[j]=id; sb[++j]=end;
    if(closing){*count=j;*bare=true;return true;}
  }
}
