(** The only entry to pi_param follows a successful promote_n
    call in the tag-four arm of pl_arm. Retain both its actual
    arguments and the heap where its returned name was obtained. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingPinReadLevel AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartPromote.
Local Notation P := AguaCheckerSourceProgram.

Lemma code : lookup P "pl_arm" = Some AguaCheckerSourceFn1298.
Proof. reflexivity. Qed.
Definition special owner := String.eqb owner "pl_arm".
Fixpoint quiet (owner:string) c := match c with
  | Seq a b | Ite _ a b => quiet owner a && quiet owner b
  | While _ a => quiet owner a
  | Call _ f _ => negb (String.eqb f "pi_param")
  | _ => true
  end.
Definition check (p:program) := forallb (fun e => special (fst e) || quiet (fst e) (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  special f || quiet f (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.

Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Produced k m x := exists s vs t,
  At "pl_arm" (Datatypes.S k) (Call [5%nat] "promote_n" [Var 0;Var 3]) s /\
  invoke P (exec P k) "promote_n" [locals s 0;locals s 3] s = Ok (vs,t) /\
  heap t = m /\ hd (W 0) vs = x.
Definition Published k s := Produced k (heap s) (locals s 0).
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At owner (Datatypes.S k) a s -> Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => quiet owner a = true
  | Call _ f es => f = "pi_param" -> forall vs, evalArgs es s = Ok vs ->
      Published k (State (heap s) (localsInit vs))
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


Lemma arm k s : Scope "pl_arm" k (body AguaCheckerSourceFn1298) s.
Proof.
  cbn [body AguaCheckerSourceFn1298].
  do 5 (split;[apply plain;reflexivity|];intros ? _ _).
  split;[apply plain;reflexivity|]. intros before _ _.
  split;[|intros;exact I]. split;[|exact I].
  split;[apply plain;reflexivity|]. intros mid Run Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & after & Args & Call & Last).
  change (Ok [locals before 0;locals before 3] = Ok args) in Args.
  injection Args as Eq. subst args mid.
  split;[|intros;exact I]. intros _ vs Eval.
  cbn [evalArgs evalE bind] in Eval. injection Eval as Values. subst vs.
  exists before,replies,after. exact (conj Path (conj Call (conj eq_refl eq_refl))).
Qed.
Lemma enter owner fd k s : lookup P owner = Some fd -> Scope owner k (body fd) s.
Proof.
  intro Lookup. pose proof (closed _ checked _ _ Lookup) as Checked.
  apply orb_true_iff in Checked as [Special|Quiet];[|exact (plain _ _ _ _ Quiet)].
  unfold special in Special. apply String.eqb_eq in Special. subst owner.
  rewrite code in Lookup. injection Lookup as Eq. subst fd.
  exact (arm k s).
Qed.
Theorem reached owner n c s : At owner n c s ->
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct abiFuelM as [|j];[exact I|]. exact (enter _ _ _ _ Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (plain _ _ _ _ IH).
  - destruct k;[exact I|exact IH].
  - destruct k;[exact I|exact (enter _ _ _ _ Lookup)].
Qed.
Theorem published owner k outputs args s values :
  At owner (Datatypes.S k) (Call outputs "pi_param" args) s ->
  evalArgs args s = Ok values -> Published k (State (heap s) (localsInit values)).
Proof. intro Path. exact (reached _ _ _ _ Path eq_refl values). Qed.
End Loaded.
End AguaLPendingParamStartPromote.
