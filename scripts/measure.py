"""Run Lake, recording wall time and Linux RSS statistics for the build."""
import os, resource, subprocess, sys, time
from pathlib import Path
start=time.monotonic()
args=["lake","build",*sys.argv[1:]]
print("Command /",*args,flush=True)
print("LEAN_NUM_THREADS /",os.environ.get("LEAN_NUM_THREADS","default"),flush=True)
p=subprocess.Popen(args)
peak=0
while p.poll() is None:
    parents={}
    rss={}
    for f in Path("/proc").glob("[0-9]*/stat"):
        try:
            words=f.read_text().split(') ')[-1].split()
            x=int(f.parent.name)
            parents[x]=int(words[1])
            rss[x]=int(words[21])*os.sysconf("SC_PAGESIZE")//1024
        except (ValueError,OSError,IndexError):
            continue
    nodes={p.pid}
    while True:
        extra={x for x,y in parents.items() if y in nodes}-nodes
        if not extra:break
        nodes.update(extra)
    peak=max(peak,sum(rss.get(x,0) for x in nodes))
    time.sleep(0.1)
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print("Exit code /",p.returncode)
print("Wall s /",round(time.monotonic()-start,3))
print("User s /",round(r.ru_utime,3))
print("System s /",round(r.ru_stime,3))
print("Max RSS KiB (ru_maxrss) /",r.ru_maxrss)
print("Peak sum of process RSS KiB (100 ms sample, counts shared mappings repeatedly) /",peak)
sys.exit(p.returncode)
