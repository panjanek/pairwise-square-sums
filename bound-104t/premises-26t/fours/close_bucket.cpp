// Compare two independently generated inventories and exhaust the larger fifth members.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Wide = unsigned __int128;
using Four = std::array<Word,4>;
using Factors = std::vector<std::pair<Word,unsigned>>;
static_assert(sizeof(Four)==32);
constexpr Word max_member=6000000000000ULL;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid census or arithmetic invariant");
}

Word root(Wide n) {
    Word r=static_cast<Word>(std::sqrt(static_cast<long double>(n)));
    while (Wide(r)*r>n) --r;
    while (Wide(r+1)*(r+1)<=n) ++r;
    return r;
}

bool square(Wide n) {
    // Bits for the squares modulo 64. Verify the table in the startup controls.
    constexpr Word residues=0x0202021202030213ULL;
    if (!((residues>>(Word(n)&63))&1)) return false;
    const Word r=root(n);
    return Wide(r)*r==n;
}

std::string decimal(Wide n) {
    std::string s;
    do { s.push_back(char('0'+n%10)); n/=10; } while(n);
    std::reverse(s.begin(),s.end());
    return s;
}

class Table {
    std::vector<std::uint32_t> smallest;
public:
    explicit Table(Word limit): smallest(limit+1) {
        for (Word p=2;p*p<=limit;++p) if(!smallest[p])
            for (Word n=p*p;n<=limit;n+=p) if(!smallest[n]) smallest[n]=p;
    }

    void append(Word n,Factors& out) const {
        require(n>0 && n<smallest.size());
        while(n>1) {
            const Word p=smallest[n] ? smallest[n] : n;
            unsigned e=0;
            do { n/=p; ++e; } while(n%p==0);
            auto it=std::find_if(out.begin(),out.end(),[p](auto kv){return kv.first==p;});
            if(it==out.end()) out.emplace_back(p,e);
            else it->second+=e;
        }
    }
};

std::vector<Word> divisors(const Factors& factors) {
    std::vector<Word> result{1};
    for(auto [p,e]:factors) {
        const auto count=result.size();
        Word power=1;
        for(unsigned j=0;j<e;++j) {
            power*=p;
            for(std::size_t k=0;k<count;++k) result.push_back(result[k]*power);
        }
    }
    return result;
}

// With r^2=a+c, s^2=b+c the positive factors (s-r),(s+r) multiply to b-a.
std::pair<Word,Word> difference(Word a,Word b,Word c) {
    const Word r=root(a+c),s=root(b+c);
    require(r*r==a+c && s*s==b+c && s>r && (s-r)*(s+r)==b-a);
    return {s-r,s+r};
}

std::set<Wide> low_anchor(const Four& f,const Table& table) {
    const Word a=f[0],b=f[1],delta=b-a;
    const auto [v,w]=difference(a,b,f[2]);
    Factors factors;
    table.append(v,factors);
    table.append(w,factors);
    std::set<Wide> hits;
    for(Word d:divisors(factors)) {
        const Word e=delta/d;
        if(d>=e || (e-d)%2) continue;
        const Word r=(e-d)/2;
        const Wide rr=Wide(r)*r;
        if(rr<=a+f[3]) continue;
        const Wide x=rr-a;
        if(square(x+f[2]) && square(x+f[3])) hits.insert(x);
    }
    return hits;
}

std::set<Wide> high_anchor(const Four& f,const Table& table) {
    const Word a=f[2],b=f[3],delta=b-a;
    const auto [v,w]=difference(a,b,f[0]);
    Factors left_factors,right_factors;
    table.append(v,left_factors);
    table.append(w,right_factors);
    const auto left=divisors(left_factors),right=divisors(right_factors);
    std::set<Wide> hits;
    // Every divisor of v*w is a product of one divisor from each factor,
    // including when v and w share primes. Repeated candidates are harmless.
    for(Word l:left) for(Word t:right) {
        const Word d=l*t,e=delta/d;
        if(d>=e || (d+e)%2) continue;
        const Word s=(d+e)/2;
        const Wide ss=Wide(s)*s;
        if(ss<=2*b) continue;
        const Wide x=ss-b;
        if(square(x+f[1]) && square(x+f[0])) hits.insert(x);
    }
    return hits;
}

std::vector<Four> rows(const char* path) {
    if(std::string(path)=="-") return {};
    std::ifstream in(path,std::ios::binary|std::ios::ate);
    const std::streamoff bytes=in.tellg();
    require(bytes>=0 && bytes%sizeof(Four)==0);
    std::vector<Four> result(bytes/sizeof(Four));
    in.seekg(0);
    in.read(reinterpret_cast<char*>(result.data()),bytes);
    require(in.good());
    std::sort(result.begin(),result.end());
    return result;
}

void controls() {
    for(Word n=0;n<8192;++n) { Word r=root(n); require(square(n)==(r*r==n)); }
    const Word r=10000000000ULL;
    const Wide huge=Wide(r)*r;
    require(root(huge-1)==r-1 && square(huge) && !square(huge+1));
    require(decimal(huge-1)=="99999999999999999999");
}

int run(int argc,char** argv) {
    if(argc!=7) return 2;
    controls();
    const Word floor=std::stoull(argv[3]),lo=std::stoull(argv[4]),hi=std::stoull(argv[5]);
    require(lo<hi && hi<=max_member);
    const Table table(2*root(2*hi)+1);
    auto first=rows(argv[1]);
    const auto second=rows(argv[2]);
    require(first==second && std::adjacent_find(first.begin(),first.end())==first.end());
    std::ofstream out(argv[6],std::ios::binary);
    require(out.good());
    out.write(reinterpret_cast<const char*>(first.data()),first.size()*sizeof(Four));
    out.close();
    require(out.good());
    Word fives=0;
    for(const Four& f:first) {
        require(0<f[0] && f[0]<f[1] && f[1]<f[2] && f[2]<f[3] && lo<f[3] && f[3]<=hi);
        require(f[0]+f[1]+f[2]+f[3]>=floor);
        for(unsigned i=0;i<4;++i) for(unsigned j=i+1;j<4;++j) require(square(f[i]+f[j]));
        auto hits=low_anchor(f,table);
        require(hits==high_anchor(f,table));
        for(Wide x:hits) {
            for(auto a:f) require(square(x+a));
            std::cout<<"five";
            for(auto a:f) std::cout<<' '<<a;
            std::cout<<' '<<decimal(x)<<'\n';
        }
        fives+=hits.size();
    }
    std::cout<<"fours "<<first.size()<<" fives "<<fives<<'\n';
    return std::cout.good()?0:2;
}

int main(int argc,char** argv) {
    try { return run(argc,argv); }
    catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 2; }
}
