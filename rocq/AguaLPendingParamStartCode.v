(** A source-wide policy for persistent names and parameter
    keys. Check every caller, including arity and both possible
    tier literals on each of the three name pushes. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLProtectedArray AguaLProtectedControlCell AguaLPendingParamStartOpen
  AguaLPendingParamStartSources AguaLPendingParamStartChain.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLProtectedArray AguaLProtectedControlCell AguaLPendingParamStartChain.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartCode.
Local Notation P := AguaCheckerSourceProgram.

Definition ordinary name := negb (existsb (String.eqb name)
  ["check";"check_b";"intern_param";"param_push";"nstr_push";"nnum_push";"nanon_push"]).
Definition first (args:list expr) := match args with
  | Const v :: _ => X64Words.eqb v (W 0) || X64Words.eqb v (W 1)
  | _ => false
  end.
Definition pushes f := String.eqb f "nanon_push" || String.eqb f "nstr_push" || String.eqb f "nnum_push".
Definition listed owner := String.eqb owner "apply_level" || String.eqb owner "rom_level" ||
  String.eqb owner "pi_param".
Definition action owner f args :=
  ordinary f || ((pushes f && first args) ||
    (((listed owner || AguaLPendingParamStartOpen.extra owner) && String.eqb f "intern_param") &&
     Nat.eqb (List.length args) 1)).
Definition intact c cmd :=
  arraySafeb (recordArray (constructorSchema c)) (fun _ => false) cmd &&
  controlSafeb (countAddress (constructorSchema c)) (fun _ => false) cmd.
Definition simple cmd :=
  (intact CAnon cmd && intact CStr cmd) && (intact CNum cmd && intact CParam cmd).
Fixpoint safe owner c :=
  match c with
  | Seq a b | Ite _ a b => safe owner a && safe owner b
  | While _ a => safe owner a
  | Call _ f args => action owner f args
  | _ => simple c
  end.
Definition check (p : program) :=
  forallb (fun e => negb (ordinary (fst e)) || safe (fst e) (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p :
  check p = true -> forall name fd, ordinary name = true -> lookup p name = Some fd ->
  safe name (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail name fd Yes Find).
Qed.


Lemma classify owner : listed owner = true -> AguaLPendingParamStartSources.listed owner.
Proof.
  unfold listed. rewrite !orb_true_iff,!String.eqb_eq.
  intros [[A|A]|A];[left|right;left|right;right];exact A.
Qed.
Lemma pushed args s values : first args = true -> evalArgs args s = Ok values ->
  exists u xs, values = u::xs /\ U u < 2.
Proof.
  destruct args as [|e tail];[discriminate|].
  destruct e as [w|x|op l r|a i|a i|a|a|cmp l r|data i|g|a t i|a t|source i|a t i|a t i high];try discriminate.
  cbn [first]. intros Choice Eval.
  cbn [evalArgs evalE bind] in Eval. destruct (evalArgs tail s) as [xs|err];[|discriminate].
  injection Eval as Eq. subst values. exists w,xs. split;[reflexivity|].
  apply orb_true_iff in Choice as [Zero|One].
  - apply X64Words.eqb_spec in Zero. subst w. reflexivity.
  - apply X64Words.eqb_spec in One. subst w. reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram W U.
Lemma keep c k cmd s r t :
  intact c cmd = true -> step P (exec P k) cmd s = Ok (r,t) ->
  Grows c (heap s) (heap t) /\ N c (heap t) = N c (heap s).
Proof.
  intros Safe Run. unfold intact in Safe. apply andb_true_iff in Safe as [A C].
  apply fixed.
  - unfold count. rewrite !add_zero.
    exact (exec_control_preserved (countAddress (constructorSchema c)) (fun _ => false)
      P (Datatypes.S k) ltac:(intros f fd No;discriminate) cmd s r t C Run).
  - intro i. pose proof (exec_array_preserved (recordArray (constructorSchema c)) (fun _ => false)
      P (Datatypes.S k) ltac:(intros f fd No;discriminate) cmd s r t A Run
      (tierA (recordArray (constructorSchema c)) (W 0)) eq_refl) as Words.
    unfold Head,field,readWord. rewrite Words. reflexivity.
Qed.
Lemma primitive k c s r t :
  simple c = true -> exec P (Datatypes.S k) c s = Ok (r,t) ->
  Good (heap s) -> Good (heap t).
Proof.
  intros Safe Run. unfold simple in Safe.
  apply andb_true_iff in Safe as [Left Right].
  apply andb_true_iff in Left as [A B]. apply andb_true_iff in Right as [C D].
  pose proof (keep CParam k c s r t D Run) as F.
  exact (carry (heap s) (heap t)
    (conj (proj1 (keep CAnon k c s r t A Run))
      (conj (proj1 (keep CStr k c s r t B Run)) (proj1 (keep CNum k c s r t C Run))))
    (proj1 F) (proj2 F)).
Qed.
End AguaLPendingParamStartCode.
