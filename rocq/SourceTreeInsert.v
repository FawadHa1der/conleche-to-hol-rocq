(** Exact recursive insert and insertIfNew for pinned Nat/unit TreeSet.
    The actual subtree size bounds discharge each balancing precondition. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeBalanceLeft SourceTreeBalanceLeftCorrect
 SourceTreeBalanceRight SourceTreeBalanceLeftLeaf.
Import SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeInsert.
Module L:=SourceTreeBalanceLeft.
Module LC:=SourceTreeBalanceLeftCorrect.
Module R:=SourceTreeBalanceRight.
Fixpoint insert key t:option Tree:=match t with
 |Leaf=>Some(Inner 1 key Leaf Leaf)
 |Inner n k l r=>match Nat.compare key k with
   |Eq=>Some(Inner n key l r)
   |Lt=>match insert key l with Some next=>L.run false k next r|None=>None end
   |Gt=>match insert key r with Some next=>R.run false k l next|None=>None end end end.
Definition insertIfNew key t:=if contains key t then Some t else insert key t.
Lemma pre old next other:RootBalance old other->old<=next->next<=S old->L.InsertPre next other.
Proof.
 intros Root Low High;destruct(Nat.eq_dec next old)as[->|Different];[left;exact Root|].
 assert(Equal:next=S old)by lia;subst next;right;split;[lia|replace(S old-1)with old by lia;exact Root].
Qed.
Theorem complete t:Balanced t->forall key,exists out,insert key t=Some out /\ Balanced out /\ size t<=size out /\ size out<=S(size t).
Proof.
 intro Balance;induction Balance as[|n k l r Left IHLeft Right IHRight Root Size];intro key.
 - exists(Inner 1 key Leaf Leaf);split;[reflexivity|split;[constructor;try constructor;unfold RootBalance;cbn[size];lia|cbn[size];lia]].
 - destruct(Nat.compare key k)eqn:Compare.
   + exists(Inner n key l r);split;[cbn[insert];rewrite Compare;reflexivity|split;[constructor;assumption|cbn[size];lia]].
   + destruct(IHLeft key)as[next[Run[Valid[Low High]]]].
     destruct(LC.complete false k next r Valid Right(pre(size l)(size next)(size r)Root Low High))as[out[Call[Good[OutSize Keys]]]].
     exists out;split;[cbn[insert];rewrite Compare,Run;exact Call|split;[exact Good|cbn[size];lia]].
   + destruct(IHRight key)as[next[Run[Valid[Low High]]]].
     assert(Symmetric:RootBalance(size r)(size l))by(unfold RootBalance in *;lia).
     destruct(R.complete false k l next Left Valid(pre(size r)(size next)(size l)Symmetric Low High))as[out[Call[Good[OutSize Keys]]]].
     exists out;split;[cbn[insert];rewrite Compare,Run;exact Call|split;[exact Good|cbn[size];lia]].
Qed.
Theorem set_complete t:Balanced t->forall key,exists out,insertIfNew key t=Some out /\ Balanced out /\ size t<=size out /\ size out<=S(size t).
Proof.
 intros Balance key;unfold insertIfNew;destruct(contains key t);[exists t;split;[reflexivity|split;[exact Balance|lia]]|apply complete;exact Balance].
Qed.
End SourceTreeInsert.
Print Assumptions SourceTreeInsert.set_complete.
