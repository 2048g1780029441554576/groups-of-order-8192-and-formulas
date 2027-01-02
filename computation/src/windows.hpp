// Included on Windows only. Make all files byte for byte the same as on Linux.
#pragma once
#include <fcntl.h>
#include <io.h>
#include <stdio.h>
#include <stdlib.h>
namespace {struct BinaryFiles{BinaryFiles(){
    _fmode=_O_BINARY;
    for(int f=0;f<3;f++)_setmode(f,_O_BINARY);
}} binary_files;}
