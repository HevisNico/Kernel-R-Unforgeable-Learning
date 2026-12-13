"""Plot a reset transient and the memory trajectory before each next stimulus."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from read_traces import cut, FIRST, PERIOD, T0, TU
import sys


def plot(src,out):
    labels=[('load2002','Both latches','#b14326','-'),
            ('exit2002','Exit only','#087769','-'),
            ('buf2002','Inverter output','#3c5a96','--')]
    ink='#122e41'
    fig,ax=plt.subplots(1,2,figsize=(12.2,5.75))
    fig.subplots_adjust(left=.075,bottom=.235,right=.96,top=.685,wspace=.31)
    fig.text(.05,.91,'Reading a correct bit can still disturb the next trial',color=ink,
             weight='bold',fontsize=18)
    fig.text(.05,.846,'SKY130 simulation   /   seed 2002   /   port 2   /   10 fF per observed output   /   no injected noise',
             color='#436077',fontsize=11.2)
    for i,(name,label,color,style) in enumerate(labels):
        with np.load(src/(name+'.npz'),allow_pickle=False) as archive:
            w={k:archive[k] for k in archive.files}
        first=cut(w,FIRST)
        dt=(first['t']*TU+T0-PERIOD+100e-9)*1e12
        a=ax[0]
        a.plot(dt,first['x2.si'],c=color,ls=style,lw=2.2,label=label)
        n=len(w['plan'])
        t=(FIRST+np.arange(n))*PERIOD+2e-6
        steady=np.interp(t,w['time'],w['vmem2'])
        ax[1].plot(1+np.arange(n),(steady-steady[0])*1e6,c=color,ls=style,lw=2.2,
                   marker=['o','o','s'][i],markevery=(i,3),ms=3.7)
    a=ax[0]
    a.axhline(.9,ls='--',color='#6f8998',lw=1)
    a.text(-55,.97,'0.9 V',color='#526a7c',fontsize=10)
    a.set(xlim=(-65,246),ylim=(-.12,1.77),yticks=[0,.45,.9,1.35],
          xlabel='Time relative to 100 ns before period end (ps)',
          ylabel='Steering voltage SI (V)')
    ax[1].set(xlim=(.5,24.5),xticks=[1,6,12,18,24],xlabel='Staggered trial',
              ylabel='Change from first pre-stimulus value (µV)')
    for a,title in zip(ax,('At reset in the first trial','Stored voltage before each pulse pair')):
        a.set_title(title,fontsize=12,weight='bold',color=ink,loc='left',pad=13)
        a.tick_params(length=0,pad=7,colors=ink)
        a.xaxis.label.set_color(ink)
        a.yaxis.label.set_color(ink)
        a.xaxis.labelpad=9
        a.yaxis.labelpad=10
        a.spines[['top','right']].set_visible(False)
        a.spines[['bottom','left']].set_color('#bfd0da')
        a.grid(axis='y',alpha=.14)
    fig.legend(*ax[0].get_legend_handles_labels(),loc='center left',
               bbox_to_anchor=(.044,.786),frameon=False,ncol=3,fontsize=11)
    fig.text(.05,.061,'The last two curves can overlap. Voltages are numerical samples. SI crossing 0.9 V is a control event, not a measured write dose.',
             fontsize=10.4,color='#3a5568')
    fig.savefig(out,dpi=150)


if __name__=="__main__":
    plot(Path(sys.argv[1]),Path(sys.argv[2]))
