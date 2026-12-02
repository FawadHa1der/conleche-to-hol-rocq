(** The stable bucket list's one-cell append update, matching the original
    head/previous-tail/next/tail pointer convention. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistLinks.
Fixpoint after(entries:list nat)node:=match entries with
 |[]=>None|head::rest=>if Nat.eqb node head then hd_error rest else after rest node end.
Lemma absent entries node:~In node entries->after entries node=None.
Proof.
 induction entries as[|head rest IH];intro Missing;[reflexivity|].
 cbn[after];destruct(Nat.eqb node head)eqn:Same.
 - apply Nat.eqb_eq in Same;subst node;exfalso;apply Missing;left;reflexivity.
 - apply IH;intro Member;apply Missing;right;exact Member.
Qed.
Lemma last_member(head:nat)rest default:In(last(head::rest)default)(head::rest).
Proof.
 revert head;induction rest as[|next rest IH];intro head;[left;reflexivity|].
 right;exact(IH next).
Qed.
Theorem append_empty added node:after[added]node=None.
Proof. cbn[after];destruct(Nat.eqb node added);reflexivity. Qed.
Theorem append_nonempty head rest added node:NoDup(head::rest)->
 after((head::rest)++[added])node=
 if Nat.eqb node(last(head::rest)added)then Some added else after(head::rest)node.
Proof.
 revert head;induction rest as[|next rest IH];intros head Distinct.
 - cbn[app after last hd_error];destruct(Nat.eqb node head);[reflexivity|apply append_empty].
 - inversion Distinct as[|x xs Missing Tail];subst.
   change((if Nat.eqb node head then Some next else after((next::rest)++[added])node)=
    (if Nat.eqb node(last(next::rest)added)then Some added else
     if Nat.eqb node head then Some next else after(next::rest)node)).
   destruct(Nat.eqb node head)eqn:Same.
   + apply Nat.eqb_eq in Same;subst node.
     assert(Different:Nat.eqb head(last(next::rest)added)=false).
     { apply Nat.eqb_neq;intro Equal;apply Missing;rewrite Equal;apply last_member. }
     rewrite Different;reflexivity.
   + rewrite(IH next Tail);reflexivity.
Qed.
Theorem appended_last_none entries added:~In added entries->after(entries++[added])added=None.
Proof.
 induction entries as[|head rest IH];intro Missing;[apply append_empty|].
 cbn[app after];destruct(Nat.eqb added head)eqn:Same.
 - apply Nat.eqb_eq in Same;subst added;exfalso;apply Missing;left;reflexivity.
 - apply IH;intro Member;apply Missing;right;exact Member.
Qed.
Lemma after_head head rest:after(head::rest)head=hd_error rest.
Proof. cbn[after];rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma after_tail head rest node:head<>node->after(head::rest)node=after rest node.
Proof.
 intro Different;cbn[after];destruct(Nat.eqb node head)eqn:Same;[|reflexivity].
 apply Nat.eqb_eq in Same;congruence.
Qed.
Inductive Chain(links:nat->option nat):option nat->list nat->Prop:=
 |chain_done:Chain links None []
 |chain_next head rest:Chain links(links head)rest->Chain links(Some head)(head::rest).
Theorem chain_with entries:NoDup entries->forall links,
 (forall node,In node entries->links node=after entries node)->
 Chain links(hd_error entries)entries.
Proof.
 intro Distinct;induction Distinct as[|head rest Missing Distinct IH];intros links Meaning;[constructor|].
 cbn[hd_error];constructor;rewrite(Meaning head(or_introl eq_refl)),after_head.
 apply IH;intros node Member;rewrite(Meaning node(or_intror Member));apply after_tail.
 intro Same;subst node;contradiction.
Qed.
Theorem exact_chain entries:NoDup entries->Chain(after entries)(hd_error entries)entries.
Proof. intro Distinct;apply chain_with;[exact Distinct|intros;reflexivity]. Qed.
End SourceHoistLinks.
Print Assumptions SourceHoistLinks.append_nonempty.
Print Assumptions SourceHoistLinks.exact_chain.
