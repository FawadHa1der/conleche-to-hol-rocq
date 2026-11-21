(** The pinned recDeps name lookup/filter and basisGate fold. Every
    candidate is an earlier record and satisfies the exact gate rule;
    sorting, adjacent deduplication and edge grouping are separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceInstallDependencyNames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallDependencyFilter.
Module B:=SourceDeferredBase.
Module N:=SourceInstallDependencyNames.
Definition allowed gate k d:=(d<?k)&&((k<=?gate)||(gate<?d)).
Definition pick hash base gate k name:=match B.baseGet hash base name with
 |None=>None|Some(_,(d,_))=>if allowed gate k d then Some d else None end.
Fixpoint collect hash base gate k names:=match names with
 |[]=>[]|name::rest=>match pick hash base gate k name with
  |None=>collect hash base gate k rest|Some d=>d::collect hash base gate k rest end end.
Definition candidates hash base gate k decl:=collect hash base gate k(N.names decl).
Definition gateStep hash base g name:=match B.baseGet hash base name with
 |None=>g|Some(_,(k,_))=>Nat.max g k end.
Definition basisGate hash base:=fold_left(gateStep hash base)N.basis 0.
Theorem allowed_spec gate k d:allowed gate k d=true<->d<k /\ (k<=gate \/ gate<d).
Proof. unfold allowed;rewrite andb_true_iff,orb_true_iff,Nat.ltb_lt,Nat.leb_le,Nat.ltb_lt;reflexivity. Qed.
Theorem selected hash base gate k names d:In d(collect hash base gate k names)->
 exists name counter position,In name names /\ B.baseGet hash base name=Some(counter,(d,position)) /\ d<k /\ (k<=gate \/ gate<d).
Proof.
 induction names as[|name rest IH];[cbn[collect];contradiction|].
 cbn[collect];unfold pick;destruct(B.baseGet hash base name)as[[counter[index position]]|]eqn:Read.
 - destruct(allowed gate k index)eqn:Allow.
   + intros[Equal|Member].
     * subst index;exists name,counter,position;split;[left;reflexivity|split;[exact Read|apply allowed_spec;exact Allow]].
     * destruct(IH Member)as[n[c[p[Inside Facts]]]];exists n,c,p;split;[right;exact Inside|exact Facts].
   + intro Member;destruct(IH Member)as[n[c[p[Inside Facts]]]];exists n,c,p;split;[right;exact Inside|exact Facts].
 - intro Member;destruct(IH Member)as[n[c[p[Inside Facts]]]];exists n,c,p;split;[right;exact Inside|exact Facts].
Qed.
Theorem candidates_earlier hash base gate k decl:
 Forall(fun d=>d<k /\ (k<=gate \/ gate<d))(candidates hash base gate k decl).
Proof.
 rewrite Forall_forall;intros d Member;destruct(selected hash base gate k(N.names decl)d Member)as[n[c[p[Inside[Read Facts]]]]];exact Facts.
Qed.
Lemma gate_increases hash base names:forall start,start<=fold_left(gateStep hash base)names start.
Proof.
 induction names;intro start;[reflexivity|cbn[fold_left];eapply Nat.le_trans;[|apply IHnames]].
 unfold gateStep;destruct(B.baseGet hash base a)as[[counter[index pos]]|];[apply Nat.le_max_l|reflexivity].
Qed.
Lemma gate_member hash base names:forall start name counter k pos,
 In name names->B.baseGet hash base name=Some(counter,(k,pos))->k<=fold_left(gateStep hash base)names start.
Proof.
 induction names as[|head rest IH];intros start name counter k pos Member Read;[contradiction|].
 cbn[fold_left];destruct Member as[->|Member].
 - unfold gateStep;rewrite Read;eapply Nat.le_trans;[apply Nat.le_max_r|apply gate_increases].
 - eapply IH;[exact Member|exact Read].
Qed.
Theorem basis_gate hash base name counter k pos:In name N.basis->
 B.baseGet hash base name=Some(counter,(k,pos))->k<=basisGate hash base.
Proof. apply gate_member. Qed.
End SourceInstallDependencyFilter.
Print Assumptions SourceInstallDependencyFilter.candidates_earlier.
Print Assumptions SourceInstallDependencyFilter.basis_gate.
