(** Complete stuck-term comparison, preserving actual string/lambda
    special cases, forward application congruence and all fallback results. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreReduction CoreCertificates CoreDefEq SourceFrame
  SourceShift SourceShiftGuards SourceShiftCalls SourceShiftReduction SourceShiftLists SourceShiftEta
  CachedLiteralReduction CachedCongruence CachedAlternatives CachedStuckEquality.
Unset Implicit Arguments.
Module SourceShiftStuck.
Import BlockInstallation CoreLiterals SourceFrame SourceShift SourceShiftGuards SourceShiftCalls.
Lemma index_equality:forall p i j,(index p i=?index p j)=(i=?j).
Proof.
  intros;apply SourceShiftGuards.bool_ext;rewrite !Nat.eqb_eq;unfold index.
  destruct(p<=?i)eqn:hi;destruct(p<=?j)eqn:hj;
    first[apply Nat.leb_le in hi|apply Nat.leb_gt in hi];first[apply Nat.leb_le in hj|apply Nat.leb_gt in hj];lia.
Qed.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Lemma apps:forall p d a b,p<=d ->Frame d a ->Frame d b ->
  CachedCongruence.apps r env(S d)(shift p a)(shift p b)=CachedCongruence.apps r env d a b.
Proof.
  intros p d a b hpd ha hb;unfold CachedCongruence.apps;rewrite !SourceShift.args,!length_map,!SourceShift.head.
  destruct(length(getAppArgs a)=?length(getAppArgs b));[|reflexivity].
  rewrite(equal_shift env r shifts p d _ _ hpd(SourceShiftLists.head_frame d a ha)(SourceShiftLists.head_frame d b hb)).
  apply bind_equal;intros ok hok;destruct ok;[apply SourceShiftLists.comparison;[exact shifts|exact hpd|apply SourceShiftLists.args_frame;exact ha|apply SourceShiftLists.args_frame;exact hb]|reflexivity].
Qed.
Theorem stuck:forall mode p d a b,p<=d ->Frame d a ->Frame d b ->
  CoreDefEq.defeqStuck mode r env(S d)(shift p a)(shift p b)=CoreDefEq.defeqStuck mode r env d a b.
Proof.
  intros mode p d a b hpd ha hb;rewrite <-!CachedStuckEquality.reference.
  pose proof(SourceShiftEta.stuck_irrelevance env r shifts frames p d a b hpd ha hb)as hf.
  pose proof(apps p d a b hpd ha hb)as happ.
  destruct a;destruct b.
  all:try pose proof(SourceShiftEta.certificate env r shifts frames mode p d _ _ _ hpd ha hb)as heta.
  all:try pose proof(SourceShiftEta.certificate env r shifts frames mode p d _ _ _ hpd hb ha)as heta'.
  all:try match type of ha with Frame ?dd(EFVar ?i _) =>match type of hb with Frame ?dd2(EFVar ?j _)=>pose proof(index_equality p i j)as hind;unfold index in hind end end.
  all:cbn[shift CachedStuckEquality.stuck]in *.
  all:repeat match goal with |-context[match ?x with _=>_ end]=>is_var x;destruct x;cbn[shift CachedStuckEquality.stuck]in * end.
  all:repeat match goal with |-context[if ?pp<=? ?i then _ else _]=>destruct(pp<=?i)eqn:?;cbn[CachedStuckEquality.stuck]in * end.
  all:try rewrite hind.
  all:try solve[exact hf].
  all:try solve[rewrite happ,hf;reflexivity].
  all:try solve[rewrite hf;reflexivity].
  all:try solve[rewrite heta,hf;reflexivity].
  all:try solve[rewrite heta',hf;reflexivity].
  all:destruct(Name_eqb n stringOfListName&&strLitSupported env);[|exact hf].
  - pose proof(equal_shift env r shifts p d _ _ hpd ha(CachedLiteralReduction.str_frame d l))as h.
    rewrite SourceShiftReduction.string_constructor in h;exact h.
  - pose proof(equal_shift env r shifts p d _ _ hpd(CachedLiteralReduction.str_frame d l)hb)as h.
    rewrite SourceShiftReduction.string_constructor in h;exact h.
Qed.
End Simulation.
End SourceShiftStuck.
Print Assumptions SourceShiftStuck.stuck.
