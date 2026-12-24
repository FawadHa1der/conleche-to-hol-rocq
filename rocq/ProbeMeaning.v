(** The included theorem has no constant references. Replacing one child
    reference changes its conclusion from P to Q. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics ProbeBytes.
Import ListNotations ProbeBytes.
Unset Implicit Arguments.
Module ProbeMeaning.
Definition proposition := ESort LZero.
Definition target (z : Case) : Expr :=
  EForall proposition (EForall proposition
    (EForall (EBVar 1) (EBVar (match z with Bad => 1 | _ => 2 end)))).
Definition body := ELam proposition (ELam proposition (ELam (EBVar 1) (EBVar 0))).
Definition header z := mkConstantVal (NStr NAnon [112;114;111;98;101]) [] (target z).
Definition record z := DeclThm (header z) body.
Section Interpretation.
Context {V : Type} `{ST : SetTheory V}.

Theorem good_member : forall (cval : Name -> (Name -> nat) -> V) env phi rho,
  interp cval env phi rho body ∈ˢ interp cval env phi rho (target Good).
Proof.
  intros cval env phi rho.
  change (lamV (univ 0) (fun p => lamV (univ 0) (fun _ => lamV p (fun h => h))) ∈ˢ
          piV (univ 0) (fun p => piV (univ 0) (fun _ => piV p (fun _ => p)))).
  apply lamV_mem.
  - intros p hp. apply lamV_mem.
    + intros q hq. apply lamV_mem.
      * intros h hh. exact hh.
      * intros h hh. left. exact hp.
    + intros q hq. apply IsTy_piV.
  - intros p hp. apply IsTy_piV.
Qed.

Theorem bad_empty : forall (cval : Name -> (Name -> nat) -> V) env phi rho t,
  Denotes cval env phi rho (target Bad) t -> forall v, ~ (v ∈ˢ t).
Proof.
  intros cval env phi rho t ht v hv.
  set (T := piV (univ 0) (fun p => piV (univ 0) (fun q => piV p (fun _ => q)))).
  assert (reading : Denotes cval env phi rho (target Bad) T).
  { unfold T, target, proposition.
    apply Denotes_pi.
    - exact (Denotes_sort cval env phi rho LZero).
    - intros p hp. apply Denotes_pi.
      + exact (Denotes_sort cval env phi _ LZero).
      + intros q hq. apply Denotes_pi.
        * apply Denotes_bvar.
        * intros h hh. apply Denotes_bvar. }
  pose proof (@Denotes_functional V ST cval env phi rho _ t T ht reading) as eq.
  rewrite eq in hv. unfold T in hv.
  pose proof (app_mem_piV hv (@unitSet_mem_univ_zero V ST)) as on_p.
  pose proof (app_mem_piV on_p (@empty_mem_univ V ST 0)) as on_q.
  pose proof (app_mem_piV on_q (@pt_mem_unitSet V ST)) as impossible.
  exact (not_mem_empty impossible).
Qed.
End Interpretation.
End ProbeMeaning.
Print Assumptions ProbeMeaning.good_member.
Print Assumptions ProbeMeaning.bad_empty.
