Print(GAPInfo.Version,"\n");
Print(LoadPackage("smallgrp"),"\n");
Print(List(SortedList(RecNames(GAPInfo.PackagesLoaded))),"\n");
QUIT;
