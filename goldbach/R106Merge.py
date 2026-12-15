# R106: consequences of substituting improved loss and switching constants.
# GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
from R87Bounds import Q, S, logq, floor
if not __debug__:raise RuntimeError("run without -O")

def lower(n):
    a=Q(1,6); b=Q('.332')
    step=(b-a)/n
    total=0
    for i in range(1,n+1):
        t=a+i*step
        total+=floor(S*step*logq((1-t)/b-1)[0]/(2*t*(1-t)))
    print('triple density',n,total)
    return Q(total,S)

def merge(loss,U):
    # The smaller pair is an input, not verified by this program.
    change=Q('.5003935')-loss
    delta=Q('3.380115')-U
    assert delta>=0 and change>=0
    H=min(lower(2000),lower(5000))
    L=change+delta*H
    central=(Q('3.66516292749')+Q('1.63860462259')+Q('.01914390354301'))/2-loss-U*Q('.36960316559')
    joint=Q('1.10870362')+2*L
    fee=U*(logq(Q(167,166))[1]+logq(Q(101,99))[1])
    band=joint-fee
    weighted=Q('.78444835')+Q('.91')*L
    assert H>=Q('.10944465185413') and fee<Q('.087791541')
    assert central>Q('.91705310') and joint>Q('1.11700566') and band>Q('1.02921412')
    assert weighted>Q('.78822578') and weighted-Q(7,3)>Q('-1.545108')
    print('scaled by',S)
    for key,val in [('H',H),('L',L),('central',central),('joint',joint),('band',band),
                    ('weighted',weighted),('residual',weighted-Q(7,3))]:
        print(key,floor(S*val))
if __name__=='__main__':
    merge(Q('.4967225'),Q('3.375729'))
