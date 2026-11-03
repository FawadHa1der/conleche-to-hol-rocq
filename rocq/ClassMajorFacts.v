(** Recursor classes need not be ordered like inductive members. The
    executed class guard gives a unique class position for every member;
    the target reader bounds that member index, and normal-form attachment
    preserves the permutation. No class/member identity is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module ClassMajorFacts.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma optionNatEq_some:forall x n,InductiveBlocks.optionNatEq x(Some n)=true<->x=Some n.
Proof. intros[n'|]n;simpl;[rewrite Nat.eqb_eq;split;congruence|split;discriminate]. Qed.
Lemma filter_zero:forall A(f:A->bool)xs,length(filter f xs)=0->forall i x,nth_error xs i=Some x->f x=false.
Proof.
  intros A f xs hz i x hx;destruct(f x)eqn:hf;[|reflexivity].
  assert(hin:In x(filter f xs))by(apply filter_In;split;[eapply nth_error_In;exact hx|exact hf]).
  apply length_zero_iff_nil in hz;rewrite hz in hin;contradiction.
Qed.
Theorem filter_one_position:forall A(f:A->bool)xs,length(filter f xs)=1->
  exists i x,nth_error xs i=Some x /\ f x=true /\ forall j y,nth_error xs j=Some y->f y=true->j=i.
Proof.
  intros A f xs;induction xs as[|a xs ih];intro hlen;[discriminate|].
  cbn[filter]in hlen;destruct(f a)eqn:ha.
  - assert(hzero:length(filter f xs)=0)by(simpl in hlen;lia).
    exists 0,a;split;[reflexivity|split;[exact ha|]].
    intros[|j]y hy hf;[reflexivity|exfalso;pose proof(filter_zero A f xs hzero j y hy);congruence].
  - destruct(ih hlen)as[i[x[hx[hf hu]]]];exists(S i),x;split;[exact hx|split;[exact hf|]].
    intros[|j]y hy hf';[inversion hy;subst;congruence|f_equal;exact(hu j y hy hf')].
Qed.
Definition Coverage k ms:=forallb(fun t=>length(filter(fun m=>InductiveBlocks.optionNatEq(majorMember m)(Some t))ms)=?1)(seq 0 k)=true.
Theorem coverage_position:forall k ms,Coverage k ms->forall t,t<k->
  exists c m,nth_error ms c=Some m /\ majorMember m=Some t /\
    forall c' m',nth_error ms c'=Some m'->majorMember m'=Some t->c'=c.
Proof.
  intros k ms hc t ht;unfold Coverage in hc;rewrite forallb_forall in hc.
  specialize(hc t ltac:(apply in_seq;lia));apply Nat.eqb_eq in hc.
  destruct(filter_one_position TargetMajor(fun m=>InductiveBlocks.optionNatEq(majorMember m)(Some t))ms hc)as[c[m[hm[htm hu]]]].
  exists c,m;split;[exact hm|split;[apply optionNatEq_some;exact htm|]].
  intros c' m' hm' ht';apply(hu c' m' hm');apply optionNatEq_some;exact ht'.
Qed.
Theorem coverage_injective:forall k ms,Coverage k ms->forall t c c' m m',t<k->
  nth_error ms c=Some m->nth_error ms c'=Some m'->majorMember m=Some t->majorMember m'=Some t->c=c'.
Proof.
  intros k ms hc t c c' m m' ht hm hm' hmt hmt';destruct(coverage_position k ms hc t ht)as[q[x[hq[hx hu]]]].
  rewrite(hu c m hm hmt),(hu c' m' hm' hmt');reflexivity.
Qed.
Theorem checked_coverage:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Coverage(InductiveBlocks.blockK p)ms.
Proof.
  intros ops env p params ctors rd ms hr;unfold checkBlockClasses in hr.
  apply bind_ok in hr as[rd'[hread hr]];apply bind_ok in hr as[keys[hkeys hr]];
    apply bind_ok in hr as[majors[hmaj hr]];apply bind_ok in hr as[[] [hg hr]].
  inversion hr;subst;apply guard_ok in hg as[hg _];exact hg.
Qed.
Theorem target_member_bound:forall env p ctors pfvs fvs ty m,
  targetMajorOf env p ctors pfvs fvs ty=ret m->forall t,majorMember m=Some t->t<InductiveBlocks.blockK p.
Proof.
  intros env p ctors pfvs fvs ty m hr t ht;unfold targetMajorOf in hr.
  destruct(getAppFn ty)eqn:hhead;try discriminate.
  destruct(InductiveBlocks.findNameIdx(InductiveBlocks.memberNames p)n)as[q|]eqn:hq.
  - apply bind_ok in hr as[ms[hms hr]];apply bind_ok in hr as[cs[hcs hr]];apply bind_ok in hr as[[] [hg hr]].
    inversion hr;subst m;simpl in ht;inversion ht;subst t;apply InductiveBlocks.findNameIdx_sound in hq.
    assert(q<length(InductiveBlocks.memberNames p))by(apply nth_error_Some;rewrite hq;discriminate).
    unfold InductiveBlocks.memberNames in H;rewrite length_map in H;exact H.
  - apply bind_ok in hr as[[] [hg hr]];apply bind_ok in hr as[q[hq' hr]];
      apply bind_ok in hr as[[] [hd hr]];apply bind_ok in hr as[[] [ho hr]];
      apply bind_ok in hr as[r[hinst hr]];apply bind_ok in hr as[ok[he hr]];apply bind_ok in hr as[[] [hg' hr]].
    inversion hr;subst m;discriminate.
Qed.
Theorem classMajors_bounds:forall ops env p ctors pfvs keys ms,
  classMajors ops env p ctors pfvs keys=ret ms->forall c m t,nth_error ms c=Some m->majorMember m=Some t->t<InductiveBlocks.blockK p.
Proof.
  intros ops env p ctors pfvs keys;induction keys as[|key keys ih];intros ms hr c m t hm ht;cbn[classMajors]in hr.
  - inversion hr;subst;destruct c;discriminate.
  - apply bind_ok in hr as[maj[hmaj hr]];apply bind_ok in hr as[[] [hpin hr]];apply bind_ok in hr as[rest[hrest hr]].
    inversion hr;subst ms;destruct c;simpl in hm.
    + inversion hm;subst;exact(target_member_bound env p ctors pfvs pfvs _ m hmaj t ht).
    + exact(ih rest hrest c m t hm ht).
Qed.
Theorem classesNfs_memberMap:forall ops env p tys tbl ms out,
  classesNfs ops env p tys tbl ms=ret out->map majorMember out=map majorMember ms.
Proof.
  intros ops env p tys tbl ms;induction ms as[|m ms ih];intros out hr;cbn[classesNfs]in hr.
  - inversion hr;reflexivity.
  - apply bind_ok in hr as[es[he hr]];apply bind_ok in hr as[rest[ht hr]];inversion hr;subst out;simpl;f_equal;exact(ih rest ht).
Qed.
End ClassMajorFacts.
Print Assumptions ClassMajorFacts.coverage_position.
Print Assumptions ClassMajorFacts.target_member_bound.
