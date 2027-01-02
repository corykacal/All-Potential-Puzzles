from collections import Counter
# year: entries, PA winner, grand prizes, other jury prizes, top-ten names without jury prize
D={
2026:(66,"Elbow Room",["Elbow Room"],["Red Treasure","Cross Twist","Ice Cream SandWitch","Mystifying Mushroom","One Way or Another","Step by Step"],["4L Mix","Loach Bed","Locus","Minimal Tokyo","Pizzeria Italiana","Shift Happens","A 3-Piece Puzzle"]),
2025:(65,"Diagonal Twins",["Fafnir's Fortress","Arch Nemesis"],["Gordian Knot","Diagonal Twins","Chained Frames","Tetromino Island"],["Tortoise Protocol","Fudge","Cold Duck Time","Tetromino+1","Toaster","Rombox","Star Puzzle"]),
2024:(80,"Hugo the Hippo",["Hugo the Hippo","Jukebox"],["Brian's Big Baffling Bolt","Brother's Key","BMSD","Broad Bins","Jammed Gem Again","Lost Vault","Piano Box","Waltz"],["Moonage M5","Perfect Entrance","Unit Puzzle","Vertigo"]),
2023:(62,"Hex Flex",["Hex Flex"],["Battery Operated Box","Coin Wallet","Trapped Bird","TIC Vault","Karakuri Packing"],["Al Bus","Chained Lumbers","Gem","Pico Lock","ze Tooth Fairy"]),
2022:(66,"Abraham's Well",["Mittan"],["Garage Box","Loki","Twinship","Bananas","Clutch 1","PKS-Hex"],["Angry Walter","Fermat","Pennytentiary","Ripple Box","Shutout"]),
2021:(75,"SD Cubed Box",["SD Cubed Box"],["Coherent Convoys","Box of the Celts","Burr Bot","Chiral 2&2","Cyclone","Flippe Ball","4 PAC"],["Boxy","Brass Monkey 4","Croissant","Feed the Monkey","OsCube","ResQ","Turtle Trip"]),
2020:(47,"Euklid for Kids",["Mutex"],["Euklid for Kids","Sisyphus","Jigsaw Cube","Grooved Three Piece Burr","Free Me 8"],["Lock Box","Where's My Hammer","CORVI 2020","10 of Diamonds"]),
2019:(61,"4L Basket",["Slammed Car"],["4L Basket","Mondrian Blocks","HoKey CoKey Lock","Mazeburr L","Rotor"],["Double Cube","Hat Trick","Peamaru","Slider","Spheres","Tetra Spinner","Wave 5"]),
2018:(67,"Casino",["Casino"],["5L Box","Trinity","Auzzle A2","Jigsaw Puzzle 29","Nosey Puzzle","TicTac's Tactics"],["Pack 012","Three Cubes","Quartet Box","Magnetic Madness","Hydrant","Wavelinks"]),
2017:(66,"Identical Twins",["Kakoi"],["Barreled Bolt","No Full Pirouette!","BurrNova","Free Me 5","Puzzle Bracelet","In a Cage"],["Tripla","Rocking Horse","Free the Marble","Ruled Cube","Tweedledum","Moulin Rouge","Galette"]),
2016:(60,"Slide Packing",["Marbles Cage"],["Slide Packing","Toolbox","Chain Store","Penta in a Box","Bitten Biscuits","WOW5"],["Matchbox Playground","Stumbling Blocks","Mr. Monkey"]),
2015:(60,"Xenia Table",["Big Ben"],["Dot Box","Xenia Table","Tai Ji","Road Blocks","4L","Number Blocks","Oh Ding!"],["Trifecta","Edelweiss","Pure Donuts","Zipper"]),
2014:(63,"Fairy's Door",["Six Locks","Cast U&U"],["Copy Device","Claws of Satan","Cassette"],["Conjuring Conundrum","Caramel Box","Golden Ratio","Infinity","Perplexing Pyramid","Pirates Wallet","Tetra-Pack"]),
2013:(60,"Dancing Shoes",["Helical Burr"],["GEAPPLE","Galaxy","Slide Twist"],["Symmetrick","Snake Case","Tri-symmetrics","TetraCubed","Bucolic Cube"]),
2012:(80,"Square in the Bag",["Double G","Smartegg"],["Ferris' Box","Houdini","Heptagon 48","RotoPrism 2"],["Blind Burr","Locked Room","The Vault","House of Mouse"]),
}
E=same=anyj=J=T=0; U=0
for y,(e,pa,g,o,t) in D.items():
    jury=set(g)|set(o); E+=e; same+=pa in g; anyj+=pa in jury
    both=10-len(t)-(pa not in jury)   # jury-prized puzzles that fill the rest of the top ten
    assert 0<=both<=len(jury),y
    print(y,e,"jury",len(jury),"in top ten",both,"| first choice: grand" if pa in g else "| first choice: prize" if pa in jury else "| first choice: no prize")
    J+=len(jury); T+=both; U+=len(t)+(pa not in jury)
print("years",len(D),"entries",E,"same",same,"any jury",anyj,"jury-prized",J,"also top ten",T, round(150/E,3), "top-ten without jury",U)
