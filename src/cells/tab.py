import json,glob,sys
for f in sorted(glob.glob('cells/free_*.json')):
    r=json.load(open(f)); 
    if int(r['la'].split('/')[0])>=int(sys.argv[1]): print(r['la'],r['gap'],[(v[0],v[1],v[2]) for k,v in r['pieces'].items()],{k:(v[0],v[1]) for k,v in r['tori'].items()},r['seconds'],r['uncertified_inputs'])
