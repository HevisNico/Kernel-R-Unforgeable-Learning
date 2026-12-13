"""Plot saved comparator decisions on both ports. No fitted waveforms."""
from pathlib import Path
import numpy as np
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from read_traces import cut, FIRST, single, TU


def illustration(path, output, case="nominal"):
    with np.load(path/(case+".npz"),allow_pickle=False) as archive:
        data={k:archive[k] for k in archive.files}
    cal=[single(cut(data,k),p) for k,p in ((10,1),(20,2))]
    grid=[.02*int(np.floor(((a+b)/2+.4)/.02+.5)) for a,b in cal]
    fig,ax=plt.subplots(2,1,figsize=(11,6.1),sharex=True)
    fig.subplots_adjust(left=.16,right=.95,top=.75,bottom=.22,hspace=.22)
    ink="#162838"
    color=("#006f83","#b04c26")
    fig.text(.055,.923,"Two pulses end. The port latches still show their order.",
             fontsize=18,color=ink,weight="bold")
    fig.text(.055,.871,"SKY130 receiver simulation    /    "+case+"    /    27 °C    /    0.40 units between inputs",
             fontsize=11,color="#3e596b")
    for a,j in zip(ax,(8,9)):
        gap,late=data["plan"][j]
        assert gap==.4
        w=cut(data,FIRST+j)
        a.axvspan(0,1.4,color="#f1f3f6")
        a.text(.7,1.5,"Input pulses",ha="center",va="center",color="#526675",fontsize=10)
        for p in (1,2):
            lo,hi=single(w,p)
            a.broken_barh([(lo,hi-lo)],(2-p-.19,.38),facecolor=color[p-1])
            s=grid[p-1]
            a.add_patch(plt.Rectangle((s-.025,2-p-.32),.05,.64,facecolor="#f4c84c",
                                      edgecolor="#78570c",linewidth=1,zorder=3))
            a.text(2.62,2-p,"1" if late==p else "0",ha="right",va="center",
                   fontsize=13,color=color[p-1],weight="bold")
        a.set_yticks([1,0],["Port 1","Port 2"],color=ink,fontsize=11)
        a.set_ylim(-.48,1.8)
        a.set_xlim(0,2.7)
        a.set_xticks(np.arange(0,2.61,.2))
        a.grid(axis="x",alpha=.12)
        a.tick_params(length=0,pad=7)
        a.spines[:].set_visible(False)
        a.text(-.185,.5,f"Port {int(late)} late",transform=a.transAxes,ha="left",va="center",
               fontsize=11,weight="bold",color=ink)
    ax[1].set_xlabel("Time from first pulse onset   (1 unit = 20 µs)",labelpad=9,fontsize=10,color=ink)
    fig.text(.055,.067,"Bars show the interval between the two recorded latch rises. Gold marks the sampling window.",
             fontsize=10,color=ink)
    fig.text(.055,.028,"The binary values use the latch voltages throughout the window. This test does not measure a fabricated device.",
             fontsize=9,color="#476273")
    fig.savefig(output,dpi=150)


if __name__=="__main__":
    illustration(Path(sys.argv[1]),Path(sys.argv[2]))
