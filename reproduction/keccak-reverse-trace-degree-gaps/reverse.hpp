// SPDX-License-Identifier: Apache-2.0
#include "reference.hpp"
#include "eliminate.hpp"
#include <cassert>
#include <cstring>

static State chi(const State &a) {
  State b;
  for (int y=0; y<25; y+=5)
    for (int x=0; x<5; ++x)
      b[y+x]=a[y+x]^(~a[y+(x+1)%5]&a[y+(x+2)%5]);
  return b;
}

static State previous(State a, int r) {
  a[0]^=RC[r];
  a=chi(chi(chi(a)));
  State b;
  for (int y=0; y<5; ++y)
    for (int x=0; x<5; ++x)
      b[x+5*y]=std::rotr(a[y+5*((2*x+3*y)%5)],ROT[x+5*y]);
  std::array<Word,5> p;
  for (int x=0; x<5; ++x) p[x]=b[x]^b[x+5]^b[x+10]^b[x+15]^b[x+20];
  // Theta sends column parity through P = I + L + zR.
  // P^192=I on five columns of 64-bit lanes. Undo it by P^191.
  for (int k : {1,2,4,8,16,32,128}) {
    const auto old=p;
    for (int x=0; x<5; ++x)
      p[x]=old[x]^old[(x+5-k%5)%5]^std::rotl(old[(x+k)%5],k);
  }
  for (int x=0; x<5; ++x) {
    Word d=p[(x+4)%5]^std::rotl(p[(x+1)%5],1);
    for (int y=0; y<5; ++y) b[x+5*y]^=d;
  }
  return b;
}

static State step(const State &a,int r) {
  State b=previous(a,r);
  State check=b;
  round(check,RC[r]);
  assert(check==a);
  return b;
}

static State random_state(Word &s) {
  State a;
  for (auto &v:a) v=draw(s);
  return a;
}

static void combine(State &dst,const State &v) {
  for (int j=0; j<25; ++j) dst[j]^=v[j];
}

