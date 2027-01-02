from collections import Counter
F={"Elbow Room":["Goh"],"Diagonal Twins":["Hashimoto"],"Fafnir":["Waier"],"Arch Nemesis":["Chilson"],"Hugo":["Yananose"],"Jukebox":["Czuriga","Folytan"],"Hex Flex":["Sound"],"Abraham":["Young"],"Mittan":["Yananose"],"SD Cubed":["Yananose"],"Euklid":["Latussek"],"Mutex":["Magill"],"4L Basket":["Miura"],"Slammed Car":["Yananose"],"Casino":["Latussek"],"Identical Twins":["O Yamamoto"],"Kakoi":["Tajima"],"Slide Packing":["Katsumoto"],"Marbles Cage":["Latussek"],"Xenia":["Toulouzas"],"Big Ben":["Moores","Yananose","Young"],"Fairy's Door":["Toulouzas"],"Six Locks":["Nightingale"],"Cast U&U":["Wong"],"Dancing Shoes":["Goh"],"Helical Burr":["Bosch"],"Square in the Bag":["Iwahiro"],"Double G":["Ahn"],"Smartegg":["Zagyvai"]}
c=Counter(d for v in F.values() for d in v)
r={d for d,n in c.items() if n>1}
print(len(F),c.most_common(6),"by repeat winners",sum(any(d in r for d in v) for v in F.values()))
