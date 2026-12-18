from sample import cases,types
for k,m in cases():
 for g in types(k):
  print(open(f".lake/{k}_{m}_"+''.join(map(str,g))+".dual").read(),end='')
