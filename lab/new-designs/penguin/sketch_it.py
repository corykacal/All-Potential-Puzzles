"""Draws pair.png and how.png and tests the contacts. python3 sketch_it.py [draft]"""
from body import *
draft="draft" in sys.argv
START=read(["._GG_.","aaGGbb","___fcc",".ddf_.","..ee.."]); END=read([".ccdd.","aa_eef","bb___f","._GG_.","..GG.."])
K=dict(draft=draft,tilt=12,yaw=-20)
if __name__=="__main__":
    pair("pair.png",lay(scene(START),rests(START)[0]),lay(scene(END),rests(END)[0]),**K)
