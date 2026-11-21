(** depsChunk's exact group/position value state. Existing positions
    append k to their group's members; a new dependency records the
    current group-array length and appends one new group. Hash storage
    uses the established finite-map value semantics. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import CachedMap ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyGroups.
Definition Group:=(nat*list nat)%type.
Record State:=mkState{positions:list(nat*nat);groups:list Group}.
Definition empty:=mkState[][] .
Definition index(s:State)d:=CachedMap.get Nat.eq_dec(positions s)d.
Definition change(gs:list Group)i k:=match nth_error gs i with
 |None=>gs|Some(d,members)=>ExportRoundsSet.set Group gs i(d,members++[k])end.
Definition add(s:State)d k:=match index s d with
 |Some i=>mkState(positions s)(change(groups s)i k)
 |None=>mkState(CachedMap.put Nat.eq_dec(positions s)d(length(groups s)))(groups s++[(d,[k])])end.
Definition Indexed(s:State):=forall d i,index s d=Some i<->exists members,nth_error(groups s)i=Some(d,members).
Theorem initial:Indexed empty.
Proof.
 intros d i;unfold empty,index;cbn[positions groups CachedMap.get];rewrite nth_error_nil.
 split;[discriminate|intros[members Impossible];discriminate].
Qed.
Theorem change_length gs i k:length(change gs i k)=length gs.
Proof. unfold change;destruct(nth_error gs i)as[[d members]|];[apply ExportRoundsSet.size|reflexivity]. Qed.
Theorem change_lookup(gs:list Group)i k d members:nth_error gs i=Some(d,members)->forall j,
 nth_error(change gs i k)j=if j=?i then Some(d,members++[k])else nth_error gs j.
Proof.
 intros Found j;unfold change;rewrite Found,ExportRoundsSet.lookup.
 assert(Inside:(i<?length gs)=true)by(apply Nat.ltb_lt;apply nth_error_Some;rewrite Found;discriminate).
 rewrite Inside;reflexivity.
Qed.
Theorem push_lookup(gs:list Group)d k:forall j,
 nth_error(gs++[(d,[k])])j=if j<?length gs then nth_error gs j else if j=?length gs then Some(d,[k])else None.
Proof.
 intro j;destruct(j<?length gs)eqn:Before.
 - apply Nat.ltb_lt in Before;apply nth_error_app1;exact Before.
 - apply Nat.ltb_ge in Before;rewrite nth_error_app2 by exact Before.
   destruct(j=?length gs)eqn:Equal.
   + apply Nat.eqb_eq in Equal;subst j;rewrite Nat.sub_diag;reflexivity.
   + apply Nat.eqb_neq in Equal;assert(0<j-length gs)by lia;destruct(j-length gs);[lia|cbn[nth_error];apply nth_error_nil].
Qed.
End SourceDependencyGroups.
Print Assumptions SourceDependencyGroups.initial.
