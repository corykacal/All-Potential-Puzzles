#!/bin/bash
# joins the parts behind the imports and runs Lean
cd /root/work/everything
(echo "import UniversalPuzzle"; echo "import CompactMachine"; echo "import EverythingLoopsKept"; echo "import EverythingThreeCopies"; echo "import EverythingNoIdleLoops"; echo "import PlatesOnRods"; cat "$@"; echo; ) > build/Joined.lean
cd build && lean4 Joined.lean 2>&1 | head -${LINES_MAX:-80}
