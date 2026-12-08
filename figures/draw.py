import numpy as np
import matplotlib.pyplot as plt
from pathlib import Path
out=Path(__file__).parent
plt.rcParams.update({'font.size':11,'font.family':'DejaVu Sans','axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
t=np.linspace(.035,np.pi/2-.035,600)
fig,ax=plt.subplots(1,2,figsize=(8.4,2.8),constrained_layout=True)
ax[0].plot(t,1/np.sin(2*t)**3,color='#176b70',lw=2.4)
ax[0].set_yscale('log');ax[0].set_ylabel(r'Relative tube mass $\sin^{-3}(2\tau)$');ax[0].set_title('Fluctuations favor the junctions',fontsize=11)
ax[1].plot(t,np.sin(2*t)**3,color='#b16c2e',lw=2.4)
ax[1].fill_between(t,np.sin(2*t)**3,color='#b16c2e',alpha=.12)
ax[1].set_ylabel(r'Relative resistance $\sin^3(2\tau)$');ax[1].set_title('Resistance lies along the arc',fontsize=11)
for a in ax:
    a.set_xlabel(r'Circle coordinate $\tau$');a.set_xlim(0,np.pi/2);a.set_xticks([0,np.pi/4,np.pi/2],['0',r'$\pi/4$',r'$\pi/2$']);a.grid(alpha=.15)
fig.savefig(out/'tube.pdf');plt.close(fig)
