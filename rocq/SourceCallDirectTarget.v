(** Refine a fixed executed leaf target to the caller's actual child
    occurrence. The refined target keeps class matching and leaf data,
    and supplies the owner equation required by container admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity BlockRecursor SourceTargetClasses
  SourceReturnedClassCoverage SourceCallLeafTarget SourceDirectCallee SourcePosTree SourceNodeOwners.
Unset Implicit Arguments.
Module SourceCallDirectTarget.
Import BlockPositivity BlockRecursors.
Theorem checked:forall ops envI envC p tys ctx out ns par owner caller c prog leaf sub us pre,
  SourceNodeOwners.ParentPtrs ns par->caller<S(length ns)->
  (caller=0->prog=nil)->
  (0<caller->forall i,owner i=SourceDirectCallee.walkOwner ns par caller i)->
  (forall t,In t sub->caller=0 \/In t(SourcePosTree.children(SourceNodeOwners.entry ns caller)))->
  (exists b,SourceReturnedClassCoverage.Related ops envI envC p tys ctx out ns c b /\
    SourceCallLeafTarget.Cases ctx ns owner caller p out c prog leaf sub us pre b)->
  exists b,SourceReturnedClassCoverage.Related ops envI envC p tys ctx out ns c b /\
    SourceCallLeafTarget.Cases ctx ns owner caller p out c prog leaf sub us pre b /\
    (forall n lv,getAppFn leaf=EConst n lv->SourceDirectCallee.Owners ns par b owner prog).
Proof.
  intros ops envI envC p tys ctx out ns par owner caller c prog leaf sub us pre parents callerBound root owners direct
    [b[related cases]].
  pose proof cases as original;destruct cases as[member|[ancestor|container]].
  - exists b;split;[exact related|split;[exact original|]].
    destruct member as[zero[m[ty[bounded[head rest]]]]];intros n lv impossible;rewrite head in impossible;discriminate.
  - exists b;split;[exact related|split;[exact original|]].
    destruct ancestor as[v[ty[h[own[selected[head rest]]]]]];intros n lv impossible;rewrite head in impossible;discriminate.
  - destruct container as (np & cs & ni & ty & positive & bounded & head & prefix & external & found & enough & total & free & scopes & inside & occurrence & key & inst & outside & count & oldDepth).
    destruct(SourceDirectCallee.checked ns par parents caller(SourceNodeOwners.entry ns b)prog owner callerBound
      (SourceNodeOwners.entry_in ns b positive bounded)occurrence(direct _ inside)root owners)
      as[b'[positive'[bounded'[entry[deeper inherited]]]]].
    exists b';split.
    + destruct related as[[zero own]|[pos[bound[run matched]]]];[lia|].
      right;split;[exact positive'|split;[exact bounded'|rewrite entry;exact(conj run matched)]].
    + split;[right;right;exists np,cs,ni,ty|intros;exact inherited].
      split;[exact positive'|split;[exact bounded'|split;[exact head|split;[exact prefix|]]]].
      split;[exact external|split;[exact found|split;[exact enough|split;[exact total|]]]].
      split;[exact free|split;[exact scopes|rewrite entry]].
      exact(conj inside(conj occurrence(conj key(conj inst(conj outside(conj count deeper)))))).
Qed.
End SourceCallDirectTarget.
Print Assumptions SourceCallDirectTarget.checked.
