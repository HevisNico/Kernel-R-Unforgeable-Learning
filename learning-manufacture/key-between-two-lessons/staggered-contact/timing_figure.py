"""Plot the revised aperture against a measured fall of the window signal."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from read_traces import cut,FIRST,single
import sys


def plot(src,out):
    with np.load(src/"mm2001.npz") as archive:
        data={k:archive[k] for k in archive.files}
    w=cut(data,FIRST)
    a,b=single(w,1)
    centres=[]
    for j in (1,10):
        p,q=single(cut(data,j),1)
        centres.append(np.floor(((p+q)/2+.4)/.02+.5)*.02)
    fg="#102f42"
    teal="#006961"
    red="#af4525"
    fig,ax=plt.subplots(figsize=(11,5.7))
    fig.subplots_adjust(left=.085,right=.96,top=.75,bottom=.235)
    fig.text(.054,.912,"Calibrating after training moves the read inside the window",
             color=fg,fontsize=17,weight="bold")
    fig.text(.054,.842,"SKY130 simulation  /  seed 2001  /  port 1 late by 0.36 units  /  first staggered trial",
             color="#436077",fontsize=11)
    t=w["t"]
    # Show the raw exit latch. It crosses the threshold while the early
    # calibration still permits a sample.
    for s,col,label in zip(centres,[red,teal],["First pulse","Last pulse"]):
        ax.axvspan(s-.025,s+.025,color=col,alpha=.16,lw=0)
        ax.axvline(s-.025,color=col,lw=.8,alpha=.7)
        ax.axvline(s+.025,color=col,lw=.8,alpha=.7)
        ax.text(s,1.56,label,ha="center",color=col,fontsize=11,weight="bold")
        ax.text(s,1.315,f"{s:.3f} ± 0.025",ha="center",color=col,fontsize=10)
    ax.axhline(.9,ls="--",color="#688698",lw=1)
    ax.text(2.19,1.01,"Threshold",color="#36546a",fontsize=10)
    ax.plot(t,w["x1.b"],color=fg,lw=2.3)
    ax.scatter([b],[.9],color=fg,s=38,zorder=4)
    ax.annotate(f"Exit at {b:.5f}",(b,.9),(2.355,.50),color=fg,size=10,
                arrowprops=dict(arrowstyle="-",lw=1,color=fg))
    ax.set_xlim(2.18,2.4)
    ax.set_ylim(-.12,2.06)
    ax.set_xticks(np.arange(2.18,2.401,.02))
    ax.set_yticks([0,.9,1.8])
    ax.set_ylabel("Exit latch (V)",labelpad=10,color=fg)
    ax.set_xlabel("Time from first pulse onset   (1 unit = 20 µs)",labelpad=8,color=fg)
    ax.spines[["top","right"]].set_visible(False)
    ax.spines[["bottom","left"]].set_color("#adc3ce")
    ax.tick_params(length=0,pad=8,colors=fg)
    fig.text(.055,.058,"A late read needs the exit latch below 0.9 V. The first calibration permits sampling past the crossing.",
             color=fg,fontsize=10.6)
    fig.savefig(out,dpi=150)


if __name__=="__main__":
    plot(Path(sys.argv[1]), Path(sys.argv[2]))
