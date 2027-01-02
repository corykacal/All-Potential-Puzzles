# writes GlobeTour.lean
I=range(4)
E=[(i,j) for i in I for j in I if i!=j]
x=lambda i,j:f"x{i}{j}"; c=lambda i,j:f"c{i}{j}"
print(len(E))
