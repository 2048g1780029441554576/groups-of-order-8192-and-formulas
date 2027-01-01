# The Process stream adapter retries TmpName() indefinitely on fail.
# Supply fresh names inside the private scratch directory or stop at once.
MakeReadWriteGlobal("TmpName");
TmpName:=function()
    local dir;
    dir:=DirectoryTemporary();
    if dir=fail then Error("private temporary directory unavailable");fi;
    return Filename(dir,"stream");
end;;
MakeReadOnlyGlobal("TmpName");
