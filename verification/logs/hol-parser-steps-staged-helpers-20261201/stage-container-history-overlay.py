from pathlib import Path
import re
r=Path('port/hol-light')
m={'Source_history_state':'Source_container_history_state','Source_history_fresh':'Source_container_history_fresh','Source_history_bare_head':'Source_container_history_bare_head','Source_history_bare_fold':'Source_container_history_bare_fold','Source_history_class_fer':'Source_container_history_class_fer','Source_history_static_state':'Source_container_history_static_bridge'}
t={'SOURCE_HISTORY_STATE':'SOURCE_CONTAINER_HISTORY_STATE','SOURCE_HISTORY_STATE_CORE':'SOURCE_CONTAINER_HISTORY_STATE_CORE','SOURCE_RECURSOR_HISTORY_STATE':'SOURCE_CONTAINER_RECURSOR_HISTORY_STATE','SOURCE_RECURSOR_HISTORY_FRESH':'SOURCE_CONTAINER_RECURSOR_HISTORY_FRESH','SOURCE_HISTORY_BARE_REC_HEAD':'SOURCE_CONTAINER_HISTORY_BARE_REC_HEAD','SOURCE_HISTORY_BARE_RECS_FOLD':'SOURCE_CONTAINER_HISTORY_BARE_RECS_FOLD','SOURCE_HISTORY_CLASS_FER':'SOURCE_CONTAINER_HISTORY_CLASS_FER','SOURCE_HISTORY_STATIC':'SOURCE_CONTAINER_HISTORY_STATIC'}
def change(s):
 for a,b in m.items():s=re.sub(r'\b'+a+r'\b',b,s).replace(a.lower()+'_theorems',b.lower()+'_theorems')
 s=re.sub(r'\b(?:'+'|'.join(t)+r')\b',lambda z:t[z.group()],s)
 return s.replace('source_historyState','source_containerHistoryState').replace('source_recursorHistoryState','source_containerRecursorHistoryState')
for old in ['source_history_bare_head','source_history_bare_fold','source_history_class_fer']:
 new=old.replace('source_history','source_container_history');p=r/(new+'.ml');assert not p.exists();p.write_text(change((r/(old+'.ml')).read_text()))
assert not Path('port/verification/logs/hol-container-history-final-checkpoint.json').exists()
for suffix in ['graph_member','graph_ready','graph_model','graph_state','bare_rules','final_static','final_rules','final_model']:
 p=r/('source_container_history_'+suffix+'.ml');s=change(p.read_text());s=s.replace('open Con_leche;;','open Con_leche;;\nopen Source_container_history_services;;');p.write_text(s)
print('STAGED native-safe actual temporary recursor overlay and final graph state contract; proofs pending')
