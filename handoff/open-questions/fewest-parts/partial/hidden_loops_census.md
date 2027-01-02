# Rules on five switches whose walls cross and touch

This serves the rows "Hidden loops on five and six switches" and "Is the double crossing the last cause?" in the list of open questions.

**Up to reordering and reversing switches there are 633,852 rules on five switches without a corner, that is, without three switches that show exactly seven of their eight settings. In 101 of them two walls cross in one place and touch in another.** Status: **computed once**, unchecked. Each of the 101 has between 15 and 20 allowed settings.

A wall is a class of changes of one switch, linked across filled squares. Two walls of different switches cross where a square is filled and touch where three of its four corners are allowed.

* The list is `raw/idle_loop/nonspecial.txt`. Each line is a number whose bit v says whether setting v is allowed.
* The program `raw/idle_loop/census.cpp` takes about 13 minutes. It also writes all 633,852 classes to a file of 2.5 MB, which is not stored here. The same program counts 331 classes without a corner on four switches. The library has 402 classes on four switches, 71 of them with a corner, so this agrees.

## Next

Look for a hidden part that repairs each of the 101 rules, or a double crossing among them.
