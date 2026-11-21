(** Exact source index correspondence implies unique group keys.
    Traversing all groups and concatenating a key's payload is therefore
    the same reading as the stored position lookup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyGroups SourceDependencyGroupRead.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyGroupKeys.
Module G:=SourceDependencyGroups.
Module R:=SourceDependencyGroupRead.
Lemma unique_nodup A(xs:list A):
 (forall i j value,nth_error xs i=Some value->nth_error xs j=Some value->i=j)->NoDup xs.
Proof.
 induction xs as[|head rest IH];intro Unique;constructor.
 - intro Member;apply In_nth_error in Member;destruct Member as[j At].
   pose proof(Unique 0(S j)head eq_refl At);discriminate.
 - apply IH;intros i j value AtI AtJ;pose proof(Unique(S i)(S j)value AtI AtJ);lia.
Qed.
Lemma key_at(gs:list G.Group)i d:nth_error(map fst gs)i=Some d->exists members,nth_error gs i=Some(d,members).
Proof.
 intro At;rewrite nth_error_map in At.
 change(option_map(fun g:G.Group=>fst g)(@nth_error G.Group gs i)=Some d)in At.
 destruct(nth_error gs i)as[[key members]|]eqn:Found;[|discriminate].
 cbn[option_map fst]in At;injection At as Equal;subst key;exists members;reflexivity.
Qed.
Theorem unique_keys s:G.Indexed s->NoDup(map fst(G.groups s)).
Proof.
 intro Valid;apply unique_nodup;intros i j key AtI AtJ.
 pose proof(proj2(Valid key i)(key_at(G.groups s)i key AtI))as GetI.
 pose proof(proj2(Valid key j)(key_at(G.groups s)j key AtJ))as GetJ;congruence.
Qed.
Fixpoint collect key(gs:list G.Group):list nat:=match gs with
 |[]=>[]|(d,members)::rest=>(if key=?d then members else[])++collect key rest end.
Lemma missing key gs:~In key(map fst gs)->collect key gs=[].
Proof.
 induction gs as[|[d members]rest IH];intro Absent;[reflexivity|].
 cbn[collect];assert(Different:(key=?d)=false)by(apply Nat.eqb_neq;intro Equal;subst d;apply Absent;left;reflexivity).
 rewrite Different;cbn[app];apply IH;intro Member;apply Absent;right;exact Member.
Qed.
Lemma selected key gs:NoDup(map fst gs)->forall i members,nth_error gs i=Some(key,members)->collect key gs=members.
Proof.
 induction gs as[|[d values]rest IH];intros Unique[|i]members At;try discriminate.
 - cbn[nth_error]in At;injection At as Equal Same;subst d values.
   inversion Unique as[|x xs Absent Rest];subst x xs;cbn[collect];rewrite Nat.eqb_refl,(missing key rest Absent),app_nil_r;reflexivity.
 - inversion Unique as[|x xs Absent Rest];subst x xs;cbn[nth_error]in At.
   assert(Different:(key=?d)=false).
   {apply Nat.eqb_neq;intro Equal;subst d;apply Absent.
    apply in_map_iff;exists(key,members);split;[reflexivity|eapply nth_error_In;exact At]. }
   cbn[collect];rewrite Different;cbn[app];apply(IH Rest i members At).
Qed.
Theorem read s key:G.Indexed s->collect key(G.groups s)=R.read s key.
Proof.
 intro Valid;destruct(G.index s key)as[i|]eqn:Get.
 - destruct(proj1(Valid key i)Get)as[members At];rewrite(R.found s key i members Get At);apply(selected key(G.groups s)(unique_keys s Valid)i members At).
 - rewrite(R.absent s key Get);apply missing;intro Member;apply In_nth_error in Member;destruct Member as[i At].
   pose proof(proj2(Valid key i)(key_at(G.groups s)i key At))as Found;rewrite Get in Found;discriminate.
Qed.
End SourceDependencyGroupKeys.
Print Assumptions SourceDependencyGroupKeys.read.
