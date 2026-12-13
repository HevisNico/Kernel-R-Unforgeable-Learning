"""Plot measured paired currents. Use the same bin edges as observe.py."""
from pathlib import Path
import numpy as np
import sys
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from observe import mean_bins
import csv


def snapshot(folder,output):
    parts=[]
    for case in ("regulated2002","reverse2002"):
        with np.load(folder/(case+".npz")) as w:
            t=w["time"]
            start,stop=22*440e-6,54*440e-6
            edges=np.linspace(start,stop,32*1100+1)
            raw=[mean_bins(t,w[k+"#branch"]*scale,edges)[:1100] for k,scale in
                 (("vdd",1e6),("vbus",-1e6))]
            parts.append(raw)
    with output.open("w",newline="") as file:
        w=csv.writer(file,lineterminator="\n")
        w.writerow(["bin_mid_us","load_first_uA","load_reverse_uA",
                    "external_first_uA","external_reverse_uA"])
        for j in range(1100):
            w.writerow([f"{(j+.5)*.4:.1f}"]+[f"{parts[r][i][j]:.11f}" for i in (0,1) for r in (0,1)])


def plot(path,dst):
    v=np.genfromtxt(path,delimiter=",",names=True)
    t=v["bin_mid_us"]
    x=v["load_first_uA"]-v["load_reverse_uA"]
    y=1000*(v["external_first_uA"]-v["external_reverse_uA"])
    fg="#112f42"
    aqua="#006c68"
    red="#af4221"
    fig,ax=plt.subplots(2,1,figsize=(11.6,6.65),sharex=True)
    fig.subplots_adjust(left=.116,right=.955,bottom=.183,top=.771,hspace=.41)
    fig.text(.055,.923,"Reversing the inputs still changes the supply current",
             color=fg,fontsize=18,weight="bold")
    fig.text(.055,.864,"SKY130 receiver with local shunt   /   first paired trial   /   same initial history   /   0.4 µs averages",
             color="#46667a",fontsize=11)
    for a,z,col,name,unit in zip(ax,(x,y),(aqua,red),("Receiver branch","External 3.3 V feed"),("µA","nA")):
        peak=np.max(abs(z))
        a.axhline(0,color="#96b0bb",lw=.8)
        a.plot(t,z,color=col,lw=1.5)
        a.set_xlim(0,120)
        a.set_ylim(-1.16*peak,1.16*peak)
        a.text(0,1.06,name,transform=a.transAxes,weight="bold",fontsize=12,color=fg)
        a.text(1,1.06,f"Largest absolute difference   {peak:.3f} {unit}",transform=a.transAxes,
               color=col,ha="right",weight="bold",fontsize=11.2)
        a.spines[["top","right"]].set_visible(False)
        a.spines[["bottom","left"]].set_color("#bfd1d9")
        a.set_ylabel(f"Difference ({unit})",labelpad=9,color=fg)
        a.tick_params(length=0,pad=6,colors=fg)
        a.grid(axis="x",alpha=.12)
    ax[1].set_xlabel("Time from period start (µs)",labelpad=8,color=fg)
    fig.text(.055,.041,"The two vertical scales differ by a factor of about 10,000. Only the first 120 µs of the 440 µs period are shown.",
             color="#39576b",fontsize=10.4)
    fig.savefig(dst,dpi=150)


if __name__=="__main__":
    if len(sys.argv)==4:
        snapshot(Path(sys.argv[1]),Path(sys.argv[2]))
    plot(Path(sys.argv[-2]),Path(sys.argv[-1]))
