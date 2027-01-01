# Extract the compressed data via SmallGrp's reader, no group generation.
LoadPackage("smallgrp");;
SmallGroup(512,1);;
f:=OutputTextFile("work/raw",false);;
SetPrintFormattingStatus(f,false);;
for i in [1..106] do
  ReadSmallLib("sml",7,512,[i]);;
  for s in SMALL_GROUP_LIB[512][i] do
    PrintTo(f,i," ",s,"\n");
  od;
od;
CloseStream(f);;
Print("DONE\n"); QUIT;
