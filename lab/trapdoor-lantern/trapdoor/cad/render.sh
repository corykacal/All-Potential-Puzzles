#!/bin/sh
# render.sh out.png "view=hero&..." [w h]
D=$(cd "$(dirname "$0")" && pwd); W=${3:-1500}; H=${4:-1100}
google-chrome --headless=new --no-sandbox --allow-file-access-from-files --use-angle=swiftshader --enable-unsafe-swiftshader --disable-component-update --disable-background-networking --hide-scrollbars --window-size=$W,$H --virtual-time-budget=8000 --screenshot="$D/renders/$1" "file://$D/render.html?$2&w=$W&h=$H" 2>&1 | grep written
