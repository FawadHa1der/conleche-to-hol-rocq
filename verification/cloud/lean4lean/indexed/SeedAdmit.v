(** Single-declaration admission of a seed graph. The executable
    result depends on visible signatures, body checking and the
    administrative guards. History certification needs no fuel. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.
From LeanPort Require Import Primitives.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof
  SeedCheck.
From Joint Require Import SeedGraph SeedInfer.
Local Unset Lia Cache.

Definition extend e m s z c := entry s m [] (paint c) (raw_term z)::e.
Definition request m s z c := submit s m [] (paint c) (raw_term z).
Definition charge s z c :=
  Nat.max (BottomAdmit.floor s c) (BottomCheck.price (cost z []) c).
Definition fits z c := BottomCheck.decision (cost z []) c=Accept tt.

Lemma value env m s z c f : name_mem m reserved_names=false -> s<>assumption ->
  admit f env (request m s z c) =
  match find_decl m env with
  | Some _ => Reject DuplicateDeclaration
  | None =>
    if BottomAdmit.floor s c<=?f then
      if Syntax.scoped 0 (raw_term z)
      then (_ <- check f env [] empty_context (raw_term z) (paint c) ;;
            Accept (extend env m s z c))
      else Reject MalformedDeclaration
    else Decline OutOfFuel
  end.
Proof.
  intros safe val.
  destruct s;[contradiction| | |];unfold request,submit,admit,checked_constant;
    rewrite ?safe,!BottomEntry.head,?BottomEntry.prop;try rewrite HorizonAdmit.ordinary by exact safe.
  all: destruct (find_decl m env);[reflexivity|].
  all: unfold BottomAdmit.floor;destruct (Nat.leb_spec 2 f);
    try destruct (Nat.leb_spec (Nat.max 2 (S (ShapeBase.right_depth (AtomView.shape c)))) f);try lia;
    destruct (Syntax.scoped 0 (raw_term z));reflexivity.
Qed.

Lemma local_check env z c f : linked env 0 z ->
  (check f env [] empty_context (raw_term z) (paint c)=Accept tt <->
   BottomCheck.price (cost z []) c<=f /\ fits z c).
Proof.
  intro hit. change empty_context with (ctx []). rewrite (@SeedInfer.checking env z [] c f 0 hit).
  unfold fits. destruct (Nat.leb_spec (BottomCheck.price (cost z []) c) f);
    [tauto|split;[discriminate|intros [bad _];lia]].
Qed.

Theorem admission env m s z c f out : linked env 0 z -> s<>assumption ->
  (admit f env (request m s z c)=Accept out <->
   name_mem m reserved_names=false /\ find_decl m env=None /\ fits z c /\
   charge s z c<=f /\ out=extend env m s z c).
Proof.
  intros hit val. destruct (name_mem m reserved_names) eqn:free.
  { split;[intro yes;pose proof (BottomEntry.necessary yes);congruence|intros [bad _];discriminate]. }
  rewrite (@value env m s z c f free val).
  destruct (find_decl m env);[split;[discriminate|intros [_ [bad _]];discriminate]|].
  rewrite (GateAdmit.scope_of_read (SeedGraph.reader hit)).
  pose proof (@local_check env z c f hit) as ok. unfold charge. rewrite Nat.max_lub_iff.
  destruct (Nat.leb_spec (BottomAdmit.floor s c) f);[|split;[discriminate|intros (_ & _ & _ & [bad _] & _);lia]].
  destruct (check f env [] empty_context (raw_term z) (paint c)) as [[]|err|d] in ok |- *;
    cbn [Syntax.bind];intuition (try congruence);subst;reflexivity.
Qed.

Lemma peel env n s T v : realizable (entry s n [] (paint T) v::env) ->
  realizable env /\ find_decl n env=None.
Proof.
  intros (tr & E & parsed & history).
  pose proof (no_shadow (proj2 (PrefixMatch.from_history parsed history))) as unique.
  set (d:=entry s n [] (paint T) v) in *.
  assert (name : decl_name d=n) by (destruct s;reflexivity).
  cbn [map] in unique. rewrite name in unique.
  assert (free : find_decl n env=None).
  { destruct (find_decl n env) as [c|] eqn:hit;[|reflexivity].
    destruct (PrefixMatch.lookup hit) as [mem eq]. exfalso.
    apply (proj1 (proj1 (NoDup_cons_iff _ _) unique)). rewrite eq. now apply in_map. }
  assert (kind : width d=PrefixMatchRead.plain) by (destruct s;reflexivity).
  cbn [scan] in parsed. rewrite kind in parsed.
  destruct (read_plain d) as [decl|] eqn:step;[|discriminate].
  destruct (scan env) as [ts|] eqn:prev;[|discriminate].
  injection parsed as <-. split;[|exact free].
  clear name. inversion history as [|A F head tail next old];subst. now exists ts,A.
Qed.

Section Step.
Variables (e:environment) (tr:list VDecl) (E:VEnv).
Hypothesis state : certified e tr E.
Variable z:SeedGraph.source.
Hypothesis hit:linked e 0 z.

Lemma typed c : fits z c <-> VHasType E 0 [] (view z) (A c).
Proof. exact (@SeedCheck.accepted e tr E state [] z 0 c hit). Qed.

Theorem extension m s c : s<>assumption ->
  (certifiable (extend e m s z c) <->
   find_decl m e=None /\ fits z c).
Proof.
  intro val. split.
  - intro yes. pose proof (proj2 (peel (realize yes))) as free.
    split;[assumption|]. apply typed.
    exact (proj1 (certificate_iff state free (BottomAdmit.read_header c) (SeedGraph.reader hit) val) yes).
  - intros [free ok].
    apply (proj2 (certificate_iff state free (BottomAdmit.read_header c) (SeedGraph.reader hit) val)).
    now apply typed.
Qed.

Theorem bridge m s c f out : s<>assumption ->
  (admit f e (request m s z c)=Accept out <->
   out=extend e m s z c /\ certifiable out /\ name_mem m reserved_names=false /\
   charge s z c<=f).
Proof.
  intro val. rewrite (@admission e m s z c f out hit val).
  split.
  - intros (safe & free & ok & room & ->).
    split;[reflexivity|]. split;[apply (extension m c val)|];tauto.
  - intros (-> & cert & safe & room). apply (extension m c val) in cert. tauto.
Qed.

End Step.

Print Assumptions value.
Print Assumptions local_check.
Print Assumptions admission.
Print Assumptions peel.
Print Assumptions typed.
Print Assumptions extension.
Print Assumptions bridge.
