// Store fixed-width rows in disjoint intervals of their largest member.
#ifndef PAIRWISE_SQUARES_FOUR_BINS_H
#define PAIRWISE_SQUARES_FOUR_BINS_H
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

class FourBins {
    std::string directory;
    std::int64_t start, ceiling, width;
    std::vector<std::FILE*> streams;
public:
    std::int64_t count=0;
    FourBins(const char* dir, std::int64_t floor, std::int64_t cap, std::int64_t bin_width)
        : directory(dir),start(floor/4),ceiling(cap),width(bin_width),
          streams(static_cast<std::size_t>((cap-start+width-1)/width),nullptr) {
        std::uint32_t one=1;
        assert(*reinterpret_cast<unsigned char*>(&one)==1);
    }
    void add(const std::array<std::int64_t,4>& row) {
        assert(start<row[3] && row[3]<=ceiling);
        std::size_t i=static_cast<std::size_t>((row[3]-start-1)/width);
        auto& handle=streams.at(i);
        if(!handle) {
            std::string path=directory+"/"+std::to_string(i)+".bin";
            handle=std::fopen(path.c_str(),"wb");
            if(!handle) throw std::runtime_error("opening census bucket");
        }
        if(std::fwrite(row.data(),sizeof(std::int64_t),4,handle)!=4)
            throw std::runtime_error("writing census bucket");
        ++count;
    }
    void finish() {
        for(auto* handle:streams)
            if(handle && std::fclose(handle)!=0) throw std::runtime_error("closing census bucket");
    }
};
#endif
