(** Read the two direct parameters from the returned
    name_get and rom_name calls. The third parameter came from
    promote_n one frame above pi_param. Account for its flag
    store and the one-unit difference in invocation fuel. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingPinReadLevel AguaLPendingParamStartPromote
  AguaCheckerSourcePart001 AguaCheckerSourcePart040 AguaCheckerSourcePart045.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartSources.
Local Notation P := AguaCheckerSourceProgram.

Lemma apply_code : lookup P "apply_level" = Some AguaCheckerSourceFn0037.
Proof. reflexivity. Qed.
Lemma wrapper_code : lookup P "pi_param" = Some AguaCheckerSourceFn1283.
Proof. reflexivity. Qed.
Definition listed owner := owner = "apply_level" \/ owner = "rom_level" \/ owner = "pi_param".
Fixpoint quiet (owner:string) c := match c with
  | Seq a b | Ite _ a b => quiet owner a && quiet owner b
  | While _ a => quiet owner a
  | Call _ f _ => negb (String.eqb f "intern_param")
  | _ => true
  end.
Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke ld64 set64.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Direct owner k outputs f es m x := exists s args vs t,
  At owner (Datatypes.S k) (Call outputs f es) s /\
  evalArgs es s = Ok args /\ invoke P (exec P k) f args s = Ok (vs,t) /\
  heap t = m /\ hd (W 0) vs = x.
Inductive Produced : string -> nat -> mem -> word -> Prop :=
| frontend k m x :
    Direct "apply_level" k [4%nat] "name_get" [Var 2] m x ->
    Produced "apply_level" k m x
| rom k m x :
    Direct "rom_level" k [4%nat;3%nat] "rom_name" [Binary BAdd (Var 0) (Const (W 1))] m x ->
    Produced "rom_level" k m x
| promoted k m x :
    AguaLPendingParamStartPromote.Produced input pins (Datatypes.S k) m x ->
    Produced "pi_param" k (set64 m (tier0 1) (W 1) (W 0)) x.
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At owner (Datatypes.S k) a s -> Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => quiet owner a = true
  | Call _ f es => f = "intern_param" -> forall key, evalArgs es s = Ok [key] ->
      Produced owner k (heap s) key
  | _ => True
  end.
Lemma plain owner k c s : quiet owner c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A0 B]. split;[exact (IHa _ _ A0)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A0 B]. exact (conj (IHa _ _ A0) (IHb _ _ B)).
  - exact Safe.
  - intro Eq;subst f;discriminate Safe.
Qed.



Lemma front k s : Scope "apply_level" k (body AguaCheckerSourceFn0037) s.
Proof.
  cbn [body AguaCheckerSourceFn0037].
  split;[apply plain;reflexivity|]. intros before _ _.
  split;[|intros;apply plain;reflexivity].
  do 3 (split;[apply plain;reflexivity|]).
  split;[|exact I]. split;[apply plain;reflexivity|]. intros mid Run Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & after & Args & Call & Last). subst mid.
  intros _ key Eval. cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst key.
  apply frontend. exists before,args,replies,after.
  exact (conj Path (conj Args (conj Call (conj eq_refl eq_refl)))).
Qed.
Lemma embedded k s : Scope "rom_level" k (body AguaCheckerSourceFn1451) s.
Proof.
  cbn [body AguaCheckerSourceFn1451].
  split;[apply plain;reflexivity|]. intros a _ _.
  split;[apply plain;reflexivity|]. intros before _ _.
  split;[|intros;apply plain;reflexivity]. split;[|exact I].
  split;[apply plain;reflexivity|]. intros mid Run Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & after & Args & Call & Last). subst mid.
  split;[|intros;apply plain;reflexivity].
  intros _ key Eval. cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst key.
  apply rom. exists before,args,replies,after.
  exact (conj Path (conj Args (conj Call (conj eq_refl eq_refl)))).
Qed.
Lemma wrapper k s :
  AguaLPendingParamStartPromote.Published input pins (Datatypes.S k) s ->
  Scope "pi_param" k (body AguaCheckerSourceFn1283) s.
Proof.
  intro Parent. cbn [body AguaCheckerSourceFn1283].
  split;[apply plain;reflexivity|]. intros a Save _.
  cbn [step evalE bind] in Save.
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [flag|err];cbn [bind] in Save;[|discriminate Save].
  injection Save as A. subst a.
  split;[apply plain;reflexivity|]. intros b Clear _.
  cbn [step evalE bind setLoc heap] in Clear.
  destruct (bound (W 1) (words (heap s) (tier0 1)));[|discriminate Clear].
  injection Clear as B. subst b.
  split;[|intros;apply plain;reflexivity].
  intros _ key Eval. change (Ok [locals s 0] = Ok [key]) in Eval.
  injection Eval as Eq. subst key. exact (promoted k (heap s) (locals s 0) Parent).
Qed.
Lemma reached owner n c s : At owner n c s -> listed owner ->
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - destruct Which as [Bad|[Bad|Bad]];discriminate Bad.
  - exact (proj1 (IH Which)).
  - exact (proj2 (IH Which) mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 (IH Which))|exact (proj2 (IH Which))].
  - exact (plain _ _ _ _ (IH Which)).
  - destruct k;[exact I|exact (IH Which)].
  - destruct k;[exact I|]. destruct Which as [Front|[ROM|Pi]];subst f.
    + rewrite apply_code in Lookup. injection Lookup as Eq. subst fd. apply front.
    + rewrite AguaLPendingPinReadLevel.code in Lookup. injection Lookup as Eq. subst fd. apply embedded.
    + rewrite wrapper_code in Lookup. injection Lookup as Eq. subst fd.
      exact (wrapper _ _ (AguaLPendingParamStartPromote.published _ _ _ _ _ _ _ _ Path Args)).
Qed.
Theorem source owner k outputs args s key :
  listed owner -> At owner (Datatypes.S k) (Call outputs "intern_param" args) s ->
  evalArgs args s = Ok [key] -> Produced owner k (heap s) key.
Proof. intros Which Path. exact (reached _ _ _ _ Path Which eq_refl key). Qed.
End Loaded.
End AguaLPendingParamStartSources.
