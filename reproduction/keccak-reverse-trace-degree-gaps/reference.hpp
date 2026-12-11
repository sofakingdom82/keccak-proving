// SPDX-License-Identifier: Apache-2.0
// Forward reference and block elimination adapted from Hrishikesh Huilgolkar,
// full-keccak-round-trace-and-count, Apache-2.0 under the project license.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string_view>
#include <vector>

using Word = uint64_t;
using State = std::array<Word,25>;
constexpr Word RC[24] = {
  0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,
  0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,
  0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
  0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,
  0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008};
constexpr int ROT[25] = {0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};

static void round(State &a, Word rc) {
  Word c[5],d[5];
  State b;
  for (int x=0;x<5;++x) c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
  for (int x=0;x<5;++x) d[x]=c[(x+4)%5]^std::rotl(c[(x+1)%5],1);
  for (int y=0;y<5;++y)
    for (int x=0;x<5;++x)
      b[y+5*((2*x+3*y)%5)]=std::rotl(a[x+5*y]^d[x],ROT[x+5*y]);
  for (int y=0;y<5;++y)
    for (int x=0;x<5;++x)
      a[x+5*y]=b[x+5*y]^((~b[(x+1)%5+5*y])&b[(x+2)%5+5*y]);
  a[0]^=rc;
}

static Word draw(Word &seed) {
  Word v=(seed+=0x9e3779b97f4a7c15ULL);
  v=(v^(v>>30))*0xbf58476d1ce4e5b9ULL;
  v=(v^(v>>27))*0x94d049bb133111ebULL;
  return v^(v>>31);
}

static void add(Word *dst, const Word *src, int start, int width) {
  for(int i=start;i<width;++i) dst[i]^=src[i];
}
static bool bit(const Word *row, int c) { return (row[c/64]>>(c%64))&1; }

