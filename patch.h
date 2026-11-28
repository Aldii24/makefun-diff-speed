// Write the actual patch directly into its JSON string. The scanner accepted only
// canonical line bytes, so LF and CR are already escaped for that string.
typedef struct { uint8_t *pos, *end; } destination;
static bool append(destination *d,const void *s,size_t n) {
  if ((size_t)(d->end-d->pos)<n) return false;
  memcpy(d->pos,s,n); d->pos+=n; return true;
}
static void number(destination *d, unsigned v) {
  uint8_t tmp[10]; unsigned used=0;
  do {tmp[used++]=(uint8_t)('0'+v%10);v/=10;} while(v);
  do {*d->pos++=tmp[--used];} while(used);
}
#define LITERAL(d,s) append(d,s,sizeof(s)-1)
static SCANNER bool line(destination *d,const uint8_t *src,const uint32_t *lines,unsigned i,
                 uint8_t prefix,unsigned bare_line) {
  unsigned len=lines[i+1]-lines[i];
  if ((size_t)(d->end-d->pos)<len+6u) return false;
  *d->pos++=prefix;
  const uint8_t *in=src+lines[i];
  if(len<=64 && d->end-d->pos>=64){
    _mm256_storeu_si256((__m256i*)d->pos,_mm256_loadu_si256((const __m256i*)in));
    if(len>32) _mm256_storeu_si256((__m256i*)(d->pos+32),_mm256_loadu_si256((const __m256i*)(in+32)));
  } else memcpy(d->pos,in,len);
  d->pos+=len;
  if(i==bare_line){memcpy(d->pos,"\\n%\\n",5);d->pos+=5;}
  return true;
}
static SCANNER int patch(w2c_engine *engine,uint8_t *mem,unsigned n,unsigned m,bool bare_a,bool bare_b) {
  uint32_t *ctx=(uint32_t*)(mem+CTX), *sa=(uint32_t*)(mem+START_A), *sb=(uint32_t*)(mem+START_B);
  uint16_t *a=(uint16_t*)(mem+IDS_A), *b=(uint16_t*)(mem+IDS_B);
  uint32_t *old=(uint32_t*)(mem+CH_0), *neu=(uint32_t*)(mem+CH_1),
           *del=(uint32_t*)(mem+CH_2), *ins=(uint32_t*)(mem+CH_3);
  line_info *stats=(line_info*)(mem+ID_META);
  unsigned p=0,s=0, common=n<m?n:m;
  while(p<common && a[p]==b[p]) {--stats[a[p]].old_info; --stats[a[p]].new_info; ++p;}
  while(s<common-p && a[n-1-s]==b[m-1-s]) {
    unsigned id=a[n-1-s]; --stats[id].old_info; --stats[id].new_info; ++s;
  }
  unsigned an=n-p-s,bn=m-p-s;
  int changes=0;
  if(an && bn) {
    ctx[0]=IDS_A+p*2;ctx[1]=an;ctx[2]=IDS_B+p*2;ctx[3]=bn;ctx[7]=p;ctx[8]=s;
    changes=(int32_t)w2c_engine_solveCertifiedWasm(engine,CTX);
    if(changes<0 || changes>=CHANGES || ctx[50]) return -1;
  } else if(an || bn) {changes=1;old[0]=neu[0]=p;del[0]=an;ins[0]=bn;}
  unsigned hunks=0,removed=0,added=0;
  for(int i=0;i<changes;i++){
    removed+=del[i];added+=ins[i];
    if(!i || old[i]>old[i-1]+del[i-1]+6)++hunks;
  }
  destination out={mem+OUTPUT+1,mem+OUTPUT+OUT_CAP-1};
  LITERAL(&out,"\"makefun-diff/1 old=");number(&out,n);LITERAL(&out," new=");number(&out,m);
  LITERAL(&out," hunks=");number(&out,hunks);LITERAL(&out," deleted=");number(&out,removed);
  LITERAL(&out," inserted=");number(&out,added);LITERAL(&out,"\\n");
  for(int i=0;i<changes;){
    int last=i;
    while(last+1<changes && old[last+1]<=old[last]+del[last]+6)last++;
    unsigned lead=old[i]<3?old[i]:3, ai=old[i]-lead, bi=neu[i]-lead;
    unsigned end=old[last]+del[last], tail=n-end<3?n-end:3;
    end+=tail;
    if(out.end-out.pos<64)return -1;
    LITERAL(&out,"@ ");number(&out,ai+1);*out.pos++=' ';number(&out,end-ai);
    *out.pos++=' ';number(&out,bi+1);*out.pos++=' ';number(&out,neu[last]+ins[last]+tail-bi);
    LITERAL(&out,"\\n");
    for(;i<=last;i++) {
      while(ai<old[i]) if(!line(&out,mem+RAW,sa,ai++,'=',bare_a?n-1:UINT32_MAX))return -1;
      for(unsigned j=0;j<del[i];j++) if(!line(&out,mem+RAW,sa,ai++,'-',bare_a?n-1:UINT32_MAX))return -1;
      for(unsigned j=0;j<ins[i];j++) if(!line(&out,mem+RAW,sb,neu[i]+j,'+',bare_b?m-1:UINT32_MAX))return -1;
    }
    while(ai<end) if(!line(&out,mem+RAW,sa,ai++,'=',bare_a?n-1:UINT32_MAX))return -1;
  }
  if(!LITERAL(&out,"\""))return -1;
  return out.pos-(mem+OUTPUT+1);
}
