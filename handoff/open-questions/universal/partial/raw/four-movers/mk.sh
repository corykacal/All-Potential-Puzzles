#!/bin/bash
# mk.sh NAME PART IMPORT
cd /root/work/four-movers; export LEAN_PATH=/root/work/four-movers/ol
(echo "import $3
namespace FourMovers
open FourSelectors
variable {R : Type} [Num R]"; cat $2.lean; echo "end FourMovers") > $1.lean
lean4 $1.lean -o ol/$1.olean 2>&1 | head -${4:-80}
