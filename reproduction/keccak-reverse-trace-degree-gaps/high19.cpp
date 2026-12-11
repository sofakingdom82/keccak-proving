// SPDX-License-Identifier: Apache-2.0
#include "reverse.hpp"
#include <omp.h>
#include <chrono>

constexpr int axes=24, tileAxes=8, depth=22, width=25*depth;
using Row=std::array<Word,width>;
using Bank=std::vector<Row>;
struct Layout {std::vector<unsigned> omit, keep;};
static std::array<Layout,axes+1> layouts() {
  std::array<Layout,axes+1> l;
  l[0]={{0},{0}};
  for (int n=0;n<axes;++n) {
    l[n+1].omit=l[n].omit;
    for (auto j:l[n].keep) l[n+1].omit.push_back((1u<<n)|l[n].omit[j]);
    for (unsigned j=0;j<l[n+1].omit.size();++j)
      if (std::popcount(l[n+1].omit[j])<5) l[n+1].keep.push_back(j);
  }
  return l;
}
static void merge(Bank &a,const Bank &b,const Layout &l) {
  size_t m=l.omit.size();
  assert(a.size()==m && b.size()==m);
  a.resize(m+l.keep.size());
  for (unsigned j=0;j<l.keep.size();++j) a[m+j]=a[l.keep[j]];
  for (size_t j=0;j<m;++j) add(a[j].data(),b[j].data(),0,width);
}
// Recompute one retained coefficient by summing every vertex of its face.
// Gray traversal uses no Moebius transform and no retained-omission layout.
static Row direct_face(State point,const State *dirs,unsigned mask) {
  std::vector<int> ids;
  for (int k=0;k<axes;++k) if((mask>>k)&1u) ids.push_back(k);
  Row sum{};
  for(unsigned v=0;v<(1u<<ids.size());++v) {
    if(v) combine(point,dirs[ids[std::countr_zero(v)]]);
    State z=point;
    for(int r=23;r>=0;--r) {
      z=step(z,r);
      if(r<depth) add(sum.data()+25*r,z.data(),0,25);
    }
  }
  return sum;
}
int main() {
  auto start=std::chrono::steady_clock::now();
  Word seed=0x8356a13ef0cb9672ULL;
  State offset=random_state(seed),dir[axes];
  for(auto &d:dir) d=random_state(seed);
  constexpr int tileN=1<<tileAxes;
  std::array<State,tileN> pattern{};
  for (unsigned j=1;j<tileN;++j) {
    pattern[j]=pattern[j&(j-1)];
    combine(pattern[j],dir[std::countr_zero(j)]);
  }
  auto l=layouts();
  constexpr int blocks=1<<(axes-1-tileAxes);
  std::array<Bank,2> parts;
  #pragma omp parallel for num_threads(2)
  for(int p=0;p<2;++p) {
    Bank truth(tileN), cur;
    std::vector<Bank> stack(axes-tileAxes);
    for(int i=0;i<blocks;++i) {
      State head=offset;
      unsigned hi=i+p*blocks;
      while(hi) {
        combine(head,dir[tileAxes+std::countr_zero(hi)]);
        hi&=hi-1;
      }
      for(int j=0;j<tileN;++j) {
        State z=head;
        combine(z,pattern[j]);
        for(int r=23;r>=0;--r) {
          z=step(z,r);
          if(r<depth) std::copy(z.begin(),z.end(),truth[j].begin()+25*r);
        }
      }
      for(int k=1;k<tileN;k*=2)
        for(int j=0;j<tileN;j+=2*k)
          for(int h=0;h<k;++h) add(truth[j+k+h].data(),truth[j+h].data(),0,width);
      cur.resize(l[tileAxes].omit.size());
      for(unsigned j=0;j<cur.size();++j) cur[j]=truth[(tileN-1)^l[tileAxes].omit[j]];
      int lv=0;
      while((i>>lv)&1) {
        merge(stack[lv],cur,l[tileAxes+lv]);
        stack[lv].swap(cur);
        ++lv;
      }
      cur.swap(stack[lv]);
      if(p==0 && (i+1)%(blocks/4)==0) {
        std::printf("%d / 4 quarters of first half complete\n",4*(i+1)/blocks);
        std::fflush(stdout);
      }
    }
    parts[p]=std::move(stack.back());
  }
  merge(parts[0],parts[1],l[axes-1]);
  for (unsigned start : {5000u,26000u}) {
    unsigned j=start;
    while(std::popcount(l[axes].omit[j])!=5) ++j;
    const unsigned mask=((1u<<axes)-1)^l[axes].omit[j];
    assert(direct_face(offset,dir,mask)==parts[0][j]);
    std::printf("Degree-19 face %06x: all 22 states matched direct vertex sum\n",mask);
  }
  std::vector<Word*> rows;
  for (auto &r:parts[0]) {
    rows.push_back(r.data());
    if(rows.size()==width*64+128) break;
  }
  assert(rows.size()==width*64+128);
  int rank=exact_rank(rows,width,8);
  double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
  std::printf("22 earlier boundaries, degree 19 and above: rank %d / %d, %.1f s\n",rank,64*width,seconds);
  return rank==64*width?0:1;
}
