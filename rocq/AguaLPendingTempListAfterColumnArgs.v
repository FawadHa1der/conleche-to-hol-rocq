(** The only callers of level_put guard the live handle. Neither
    branches nor the sparse finder overwrite that local on the path
    to lsp_put. This argument uses no table invariant. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLPendingSliceCopies
  AguaLPendingLqPath AguaLPendingTempHandles AguaLPendingTempIntern
  AguaCheckerSourcePart001 AguaCheckerSourcePart016 AguaCheckerSourcePart028
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLPendingLqPath AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterColumnArgs.
Local Notation P := AguaCheckerSourceProgram.
Lemma front_code : lookup P "front_init" = Some AguaCheckerSourceFn0530.
Proof. reflexivity. Qed.
Lemma apply_code : lookup P "apply_level" = Some AguaCheckerSourceFn0037.
Proof. reflexivity. Qed.
Lemma level_code : lookup P "level_put" = Some AguaCheckerSourceFn0906.
Proof. reflexivity. Qed.
Definition special owner := String.eqb owner "front_init" ||
  String.eqb owner "apply_level" || String.eqb owner "level_put".
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "level_put" || String.eqb f "lsp_put")
  | _ => true
  end.
Definition check (p:program) := forallb (fun e => special (fst e) || quiet (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  special f || quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => forall vs, evalArgs es s = Ok vs ->
      (f = "level_put" -> Low (localsInit vs 1)) /\
      (f = "lsp_put" -> Low (localsInit vs 2))
  | _ => True
  end.
Lemma plain k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];
     try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - intros vs Args. split;intro Eq;subst f;discriminate Safe.
Qed.
Lemma guarded k s outputs e x :
  Scope k (Seq (Ite (Compare Ule (Const (W 4294967296)) (Var x)) (Stop (Const (W 0))) Skip)
    (Seq (Call outputs "level_put" [e;Var x]) (Return [Const (W 0)]))) s.
Proof.
  split;[apply plain;reflexivity|]. intros t Check.
  destruct (AguaLPendingSliceCopies.eligible _ _ _ _ Check) as [End Test]. subst t.
  change (Ok (U (W 4294967296) <=? U (locals s x)) = Ok false) in Test.
  injection Test as Narrow. rewrite AguaLPendingTempIntern.limit in Narrow.
  split;[|intros;apply plain;reflexivity]. intros vs Args.
  cbn [evalArgs] in Args. destruct (bind_ok Args) as [key [_ Rest]].
  cbn [evalE bind] in Rest. injection Rest as Eq. subst vs.
  split;[intro;exact (proj1 (Z.leb_gt _ _) Narrow)|discriminate].
Qed.
Lemma front k s : Scope k (body AguaCheckerSourceFn0530) s.
Proof.
  cbn [body AguaCheckerSourceFn0530].
  do 4 (split;[apply plain;reflexivity|];intros ? _).
  apply guarded.
Qed.
Lemma apply_level k s : Scope k (body AguaCheckerSourceFn0037) s.
Proof.
  cbn [body AguaCheckerSourceFn0037].
  do 2 (split;[apply plain;reflexivity|];intros ? _).
  apply guarded.
Qed.
Lemma skip k c d s :
  quiet c = true -> AguaLPendingSliceCopies.unwritten 1 c = true ->
  Low (locals s 1) ->
  (forall mid, Low (locals mid 1) -> Scope k d mid) -> Scope k (Seq c d) s.
Proof.
  intros Clear Untouched Small Rest. split;[apply plain;exact Clear|].
  intros t Run. apply Rest.
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  rewrite (post_locals Post 1%nat (AguaLPendingSliceCopies.outside _ _ Untouched)).
  exact Small.
Qed.
Lemma level k s : Low (locals s 1) -> Scope k (body AguaCheckerSourceFn0906) s.
Proof.
  intro Small. cbn [body AguaCheckerSourceFn0906].
  do 5 (apply skip;[reflexivity|reflexivity|exact Small|];clear Small;intros ? Small).
  split;[|intros;apply plain;reflexivity]. intros vs Args.
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst vs.
  split;[discriminate|intro;exact Small].
Qed.
Section Root.
Variable fuel : nat.
Variable initial : mem.
Local Notation site := (Reach "check_a" fuel [W 0] initial).
Definition At n c s :=
  match n with O => True | Datatypes.S k => Scope k c s end.
Lemma path owner n c s : site owner n c s -> At n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k];[exact I|]. apply plain.
    destruct (proj1 (orb_true_iff _ _) (closed _ checked _ _ Lookup)) as [Bad|Clear].
    + discriminate Bad.
    + exact Clear.
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k as [|k];[exact I|].
    pose proof (closed _ checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ Clear)].
    unfold special in Special. apply orb_true_iff in Special as [Init|Put].
    + apply orb_true_iff in Init as [Front|Apply].
      * apply String.eqb_eq in Front. subst f. rewrite front_code in Lookup.
        injection Lookup as Eq. subst fd. exact (front _ _).
      * apply String.eqb_eq in Apply. subst f. rewrite apply_code in Lookup.
        injection Lookup as Eq. subst fd. exact (apply_level _ _).
    + apply String.eqb_eq in Put. subst f. rewrite level_code in Lookup.
      injection Lookup as Eq. subst fd. apply level. exact (proj1 (IH values Args) eq_refl).
Qed.
End Root.
End AguaLPendingTempListAfterColumnArgs.
Print Assumptions AguaLPendingTempListAfterColumnArgs.checked
  AguaLPendingTempListAfterColumnArgs.level AguaLPendingTempListAfterColumnArgs.path.
