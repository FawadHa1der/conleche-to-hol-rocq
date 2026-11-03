(** Specialize persistent WF characteristic clauses at actual numeral values.
    Structural operations in their hypotheses are supplied by their separately
    checked certificates. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel CoreNative CoreLiterals OpenTyping
  LiteralSound NatOperationChecks NatEquationContext NatEquationInvariant NatRecurrenceValues NatRecurrenceGround
  NatWfChecks NatWfInvariant NatWfAccepted NatWfValueClauses.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfGroundContext.
Import CoreNative CoreLiterals OpenTyping NatOperationChecks NatEquationContext NatWfChecks.
Section Context.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Let cv := em_cval m.
Let value := NatRecurrenceGround.value env cv phi.
Let number := NatRecurrenceGround.number cv phi.
Let enabled := NatRecurrenceGround.enabled env.
Hypothesis structural : NatEquationInvariant.Certified env cv.
Hypothesis wf : NatWfInvariant.Certified env cv.
Lemma guard : forall c, Name_mem c natOpWfNames=true -> enabled c -> natOpGuard env c=true.
Proof. intros c hc he; exact (proj1 (NatWfInvariant.pins env cv wf phi c hc he)). Qed.
Lemma nat_supported : forall c, Name_mem c natOpWfNames=true -> enabled c -> natLitSupported env=true.
Proof. intros c hc he; pose proof (guard c hc he) as h; unfold natOpGuard in h; apply andb_true_iff in h as [h _]; apply andb_true_iff in h as [h _]; exact h. Qed.
Lemma dependencies : forall c, Name_mem c natOpWfNames=true -> enabled c ->
  forall n, In n (natOpDeps c) -> enabled n.
Proof. intros c hc he n hi; exact (NatRecurrenceGround.dependencies_stored env c (guard c hc he) n hi). Qed.
Lemma zero : natLitSupported env=true -> value natZeroName=number 0.
Proof.
  intro hn; destruct (LiteralSound.nat_guard env hn) as [_ [[ci [hf [hp ht]]] _]].
  unfold value,NatRecurrenceGround.value,number,NatRecurrenceGround.number; cbn [interp interp_natLit]; rewrite hf,hp; reflexivity.
Qed.
Lemma successor : natLitSupported env=true -> forall n,
  NatRecurrenceValues.op1 app value natSuccName (number n)=number (S n).
Proof. intros hn n; symmetry; exact (NatRecurrenceGround.successor env cv phi hn n). Qed.
Lemma structural_result : forall c a b out,
  Name_mem c natOpNames=true -> Name_mem c binaryNames=true -> enabled c -> natOpResult c a b=Some out ->
  NatRecurrenceValues.op2 app value c (number a) (number b)=interp cv env phi (fun _=>empty) out.
Proof.
  intros c a b out hc hb he hr.
  exact (proj2 (NatEquationInvariant.ground env m structural phi c a b out hc hb he hr (fun _=>empty))).
Qed.
Lemma add : enabled natAddName -> forall a b,
  NatRecurrenceValues.op2 app value natAddName (number a) (number b)=number (a+b).
Proof. intros he a b; exact (structural_result natAddName a b (ELit (LitNat (a+b))) eq_refl eq_refl he eq_refl). Qed.
Lemma sub : enabled natSubName -> forall a b,
  NatRecurrenceValues.op2 app value natSubName (number a) (number b)=number (a-b).
Proof. intros he a b; exact (structural_result natSubName a b (ELit (LitNat (a-b))) eq_refl eq_refl he eq_refl). Qed.
Lemma mul : enabled natMulName -> forall a b,
  NatRecurrenceValues.op2 app value natMulName (number a) (number b)=number (a*b).
Proof. intros he a b; exact (structural_result natMulName a b (ELit (LitNat (a*b))) eq_refl eq_refl he eq_refl). Qed.
Lemma ble : enabled natBleName -> forall a b,
  NatRecurrenceValues.op2 app value natBleName (number a) (number b)=value (if Nat.leb a b then boolTrueName else boolFalseName).
Proof. intros he a b; exact (structural_result natBleName a b (EConst (if Nat.leb a b then boolTrueName else boolFalseName) []) eq_refl eq_refl he eq_refl). Qed.
Lemma ground : forall c, Name_mem c natOpWfNames=true -> enabled c -> forall a b stmt,
  In stmt (divModCertStmts c) ->
  Forall (NatWfValueClauses.Equation env cv phi (push (number b) (push (number a) (fun _=>empty)))) (fst stmt) ->
  NatWfValueClauses.Equation env cv phi (push (number b) (push (number a) (fun _=>empty))) (snd stmt).
Proof.
  intros c hc he a b stmt hin hhyps; destruct (wf phi c hc he) as [hg hh].
  apply Forall_forall with (x:=stmt) in hh; [|exact hin].
  apply (NatWfValueClauses.statement env m phi c hc hg stmt hin hh); [|exact hhyps].
  pose proof (nat_supported c hc he) as hn; destruct (LiteralSound.nat_guard env hn) as [hNat _].
  apply (NatEquationContext.sat env m phi hNat (fun _=>empty)).
  - exact (proj2 (proj2 (proj2 (LiteralSound.nat_infer_sound m phi [] a hn (fun _=>empty) I)))).
  - exact (proj2 (proj2 (proj2 (LiteralSound.nat_infer_sound m phi [] b hn (fun _=>empty) I)))).
Qed.
Lemma one : forall c, Name_mem c natOpWfNames=true -> enabled c -> forall a b hyp target,
  In ([hyp],target) (divModCertStmts c) ->
  NatWfValueClauses.Equation env cv phi (push (number b) (push (number a) (fun _=>empty))) hyp ->
  NatWfValueClauses.Equation env cv phi (push (number b) (push (number a) (fun _=>empty))) target.
Proof. intros c hc he a b hyp target hi hh; apply (ground c hc he a b ([hyp],target) hi); constructor; [exact hh|constructor]. Qed.
Lemma two : forall c, Name_mem c natOpWfNames=true -> enabled c -> forall a b hyp1 hyp2 target,
  In ([hyp1;hyp2],target) (divModCertStmts c) ->
  NatWfValueClauses.Equation env cv phi (push (number b) (push (number a) (fun _=>empty))) hyp1 ->
  NatWfValueClauses.Equation env cv phi (push (number b) (push (number a) (fun _=>empty))) hyp2 ->
  NatWfValueClauses.Equation env cv phi (push (number b) (push (number a) (fun _=>empty))) target.
Proof. intros c hc he a b h1 h2 target hi hh1 hh2; apply (ground c hc he a b ([h1;h2],target) hi); constructor; [exact hh1|constructor; [exact hh2|constructor]]. Qed.
End Context.
End NatWfGroundContext.
Print Assumptions NatWfGroundContext.ground.
