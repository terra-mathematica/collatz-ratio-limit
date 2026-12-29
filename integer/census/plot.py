"""Reproduce the chart in the proof guide. Requires matplotlib."""
from pathlib import Path
import csv
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
here = Path(__file__).parent
rows = list(csv.DictReader((here / 'height_one.csv').open()))[1:]
plt.rcParams.update({'pdf.fonttype':42, 'font.size':10, 'axes.spines.top':False, 'axes.spines.right':False,
                     'axes.spines.left':False, 'axes.spines.bottom':False, 'text.color':'#183652',
                     'axes.labelcolor':'#183652', 'xtick.color':'#183652', 'ytick.color':'#183652'})
f, ax = plt.subplots(figsize=(6.55,2.77),dpi=156)
for k,label,color,m,l in [('all','All roots','#15375a','o','-'),('off','Outside the candidate set','#008373','s','--')]:
    ax.semilogy([int(v['a']) for v in rows],[int(v[k+'_M'])/int(v[k+'_argmax']) for v in rows],
        color=color, label=label, linewidth=1.6,linestyle=l, marker=m, markersize=3.6)
ax.set_xticks([1,5,10,15,20,25,30])
ax.set_xlabel(r'Octave $a$, with $2^{a-1}<n\leq 2^a$', labelpad=5)
ax.set_ylabel(r'Maximum of $M(1,n)/n$', labelpad=6)
ax.set_yticks([1,1e-2,1e-4,1e-6])
ax.set_xlim(0.7,30.5)
ax.set_ylim(1e-7,1.8)
ax.tick_params(which='both',length=0)
ax.grid(True,axis='y',color='#d8e5e9',linewidth=.8)
ax.legend(loc='upper right', frameon=False, handlelength=2.2,fontsize=9.4)
f.tight_layout(pad=.4)
f.savefig(here.parent/'guide'/'octaves.pdf',metadata={'Author':'Terra Mathematica','Title':'Maximal height-one fraction by octave','CreationDate':None})
