// SPDX-License-Identifier: Apache-2.0
// Adapted from the same forward-trace note as reference.hpp.
static int block_rank(std::vector<Word*> order, int width, int block){
  const int cols=64*width,rows=order.size();
  std::vector<Word> table((1<<block)*width);
  int rank=0;
  for(int start=0;start<cols;start+=block) {
    const int anchor=rank, from=start/64, upto=std::min(start+block,cols);
    int pivots[8];
    for(int c=start;c<upto;++c) {
      int pivot=rank;
      for(;pivot<rows;++pivot) {
        for(int j=anchor;j<rank;++j)
          if(bit(order[pivot],pivots[j-anchor]))
            add(order[pivot],order[j],from,width);
        if(bit(order[pivot],c)) break;
      }
      if(pivot==rows) continue;
      std::swap(order[rank],order[pivot]);
      pivots[rank-anchor]=c;
      for(int j=anchor;j<rank;++j)
        if(bit(order[j],c)) add(order[j],order[rank],from,width);
      ++rank;
    }
    const int count=rank-anchor;
    for(int k=1;k<(1<<count);++k) {
      Word *dest=&table[k*width];
      const Word *v=&table[(k&(k-1))*width],*p=order[anchor+std::countr_zero(static_cast<unsigned>(k))];
      for(int j=from;j<width;++j) dest[j]=v[j]^p[j];
    }
    for(int i=rank;i<rows;++i) {
      int k=0;
      for(int j=0;j<count;++j) if(bit(order[i],pivots[j])) k|=1<<j;
      if(k) add(order[i],&table[k*width],from,width);
    }
  }
  return rank;
}

#ifdef USE_M4RI
#include <m4ri/m4ri.h>
#endif

// Serialize just the selected binary observations, before either elimination.
static int exact_rank(const std::vector<Word*> &rows,int width,int block) {
  if (auto *path=std::getenv("REVERSE_TRACE_MATRIX")) {
    FILE *out=std::fopen(path,"wb");
    if (!out) std::abort();
    for (auto r:rows)
      if (std::fwrite(r,sizeof(Word),width,out)!=(size_t)width) std::abort();
    if (std::fclose(out)) std::abort();
  }
#ifdef USE_M4RI
  mzd_t *a=mzd_init(rows.size(),64*width);
  for (unsigned i=0;i<rows.size();++i)
    for(int j=0;j<width;++j) mzd_row(a,i)[width-1-j]=rows[rows.size()-1-i][j];
  int rank=mzd_echelonize_pluq(a,0);
  mzd_free(a);
  return rank;
#else
  return block_rank(rows,width,block);
#endif
}
