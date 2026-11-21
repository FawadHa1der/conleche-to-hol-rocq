(** Exact pinned recursive erasure, including its cached-size direction
    for glue and the source erasure-balancing preconditions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeViews SourceTreeGlue
 SourceTreeBalanceLeft SourceTreeBalanceLeftCorrect SourceTreeBalanceRight.
Import SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeErase.
Module V:=SourceTreeViews.
Module G:=SourceTreeGlue.
Module L:=SourceTreeBalanceLeft.
Module LC:=SourceTreeBalanceLeftCorrect.
Module R:=SourceTreeBalanceRight.
Fixpoint run key t:option Tree:=match t with
 |Leaf=>Some Leaf
 |Inner _ k l r=>match Nat.compare key k with
   |Eq=>G.run l r
   |Lt=>match run key l with None=>None|Some next=>R.run true k next r end
   |Gt=>match run key r with None=>None|Some next=>L.run true k l next end end end.
Theorem complete t:Balanced t->forall key,exists out,run key t=Some out /\
 Balanced out /\ size t-1<=size out /\ size out<=size t.
Proof.
 intro Balance;induction Balance as[|n k l r Left IHLeft Right IHRight Root Size];intro key.
 - exists Leaf;split;[reflexivity|split;[constructor|cbn[size];lia]].
 - cbn[run];destruct(Nat.compare key k)eqn:Compare.
   + destruct(G.complete l r Left Right Root)as[out[Call[Good[Metadata Keys]]]].
     exists out;split;[exact Call|split;[exact Good|cbn[size];lia]].
   + destruct(IHLeft key)as[next[Call[Good[Low High]]]];rewrite Call.
     assert(Pre:L.ErasePre(size r)(size next))by(apply(V.erase_pre(size r)(size l)(size next));unfold RootBalance in *;lia).
     destruct(R.complete true k next r Good Right Pre)as[out[Step[Valid[OutSize OutKeys]]]].
     exists out;split;[exact Step|split;[exact Valid|cbn[size];lia]].
   + destruct(IHRight key)as[next[Call[Good[Low High]]]];rewrite Call.
     assert(Pre:L.ErasePre(size l)(size next))by(apply(V.erase_pre(size l)(size r)(size next));unfold RootBalance in *;lia).
     destruct(LC.complete true k l next Left Good Pre)as[out[Step[Valid[OutSize OutKeys]]]].
     exists out;split;[exact Step|split;[exact Valid|cbn[size];lia]].
Qed.
End SourceTreeErase.
Print Assumptions SourceTreeErase.complete.
