(** A recursively closed subset of the actual source language, containing
    all scalar stores, assignments, scans, copies, sequence and conditionals. Its
    source classification is proved independently of machine execution. *)
From ConLeche Require Import AguaL AguaLBoundsOnly AguaLCompileContext AguaLCompileValues AguaLIfCommand AguaLNormalStatement.
Import AguaLBoundsOnly AguaLCompileContext AguaLCompileValues AguaLIfCommand AguaLNormalStatement.
Set Implicit Arguments.
Module AguaLDataStatements.
Inductive DataStatement : AguaL.stmt -> Prop :=
| DSkip : DataStatement AguaL.Skip
| DAssign x e : DataStatement (AguaL.Assign x e)
| DByte a i e : DataStatement (AguaL.St8 a i e)
| DWord a i e : DataStatement (AguaL.St64 a i e)
| DTier a tier i e : DataStatement (AguaL.St64T a tier i e)
| DPacked a tier i e : DataStatement (AguaL.St32T a tier i e)
| DGlobal g e : DataStatement (AguaL.GSet g e)
| DScan x a i e classes : DataStatement (AguaL.Scan8 x a i e classes)
| DCopy64 da di sa si n : DataStatement (AguaL.Copy64 da di sa si n)
| DCopy8W da di sa si n : DataStatement (AguaL.Copy8W da di sa si n)
| DSeq a b : DataStatement a -> DataStatement b -> DataStatement (AguaL.Seq a b)
| DIf condition a b : DataStatement a -> DataStatement b -> DataStatement (AguaL.Ite condition a b).
Definition NormalOutcome (r:AguaL.result (AguaL.signal*AguaL.state)) := match r with
  | AguaL.Ok (signal,_)=>signal=AguaL.Normal | AguaL.Error err=>err=AguaL.OutOfBounds end.
Lemma normal_evalE e l f : (forall value,NormalOutcome (f value)) -> NormalOutcome (AguaL.bind (AguaL.evalE e l) f).
Proof.
  intro Next; destruct (AguaL.evalE e l) as [value|err] eqn:Eval; [apply Next|eapply evalE_error_is_bounds; exact Eval].
Qed.
Lemma normal_evalC condition l f : (forall value,NormalOutcome (f value)) -> NormalOutcome (AguaL.bind (AguaL.evalC condition l) f).
Proof.
  intro Next; destruct (AguaL.evalC condition l) as [value|err] eqn:Eval; [apply Next|eapply evalC_error_is_bounds; exact Eval].
Qed.
Lemma normal_evalWarr a l f : (forall value,NormalOutcome (f value)) -> NormalOutcome (AguaL.bind (AguaL.evalWarr a l) f).
Proof.
  intro Next; destruct a; cbn [AguaL.evalWarr AguaL.bind]; [apply Next|].
  destruct (AguaL.evalE e l) as [value|err] eqn:Eval; [apply Next|eapply evalE_error_is_bounds; exact Eval].
Qed.
Theorem data_statement_signal p fuel s : DataStatement s -> NormalSignal p fuel s.
Proof.
  intro Data; induction Data; unfold NormalSignal in *; intro l; fold NormalOutcome; cbn [AguaL.step].
  all: try solve [repeat first [apply normal_evalE; intro|apply normal_evalWarr; intro]; try reflexivity;
    match goal with |-NormalOutcome (if ?test then _ else _) =>destruct test; reflexivity end].
  - destruct (AguaL.step p (AguaL.exec p fuel) a l) as [[signal mid]|err] eqn:Step.
    + pose proof (IHData1 l) as Signal; rewrite Step in Signal; subst signal; apply IHData2.
    + pose proof (IHData1 l) as Error; rewrite Step in Error; exact Error.
  - apply normal_evalC; intros []; [apply IHData1|apply IHData2].
Qed.
Lemma data_statement_no_tail c a b : DataStatement a -> tailCode c a b=None.
Proof. intro Data; destruct Data; reflexivity. Qed.
Lemma data_statement_no_abort c a b : DataStatement a -> specialAbortIte c a b=false.
Proof. intro Data; destruct Data; reflexivity. Qed.
Print Assumptions data_statement_signal.
End AguaLDataStatements.
