// Encode each 64-bit candidate as twelve ASCII characters for Lean.
// c++ -std=c++17 -O3 compiled/five_text.cpp -o /tmp/five_text
// /tmp/five_text
#include <cassert>
#include <cstdint>
#include <fstream>
int main() {
    std::ifstream in("compiled/five_hints.bin",std::ios::binary);
    assert(in);
    std::ofstream out("compiled/five_hints.txt",std::ios::binary);
    uint64_t row;
    while(in.read(reinterpret_cast<char*>(&row),8)){
        char data[12];
        for(int j=0;j<7;j++)data[j]=32+((row>>(25+6*j))&63);
        for(int j=0;j<5;j++)data[7+j]=32+(((row&0x1ffffff)>>(6*j))&63);
        out.write(data,12);
    }
    assert(in.eof()&&out);
}
