(** The three arm-specific traversal closures. A nested promotion can
    recurse through the same arm or call a smaller arm. For each name
    bracket the stored names may grow but the old views survive, including
    all scratch views. No effect premise is required at a name bracket. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLInlineBody AguaLArenaPool AguaLPendingPromoteSize
  AguaLPendingGraphPath AguaLPendingLqPath AguaLPendingGraphPromote
  AguaLPendingGraphDispatch AguaLPendingPromoteBracket AguaLPendingPromoteString
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaPool AguaLPendingGraphPath
  AguaLPendingLqPath AguaLPendingGraphPromote.
Open Scope string_scope.
Open Scope list_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingPromoteArms.
Local Notation P := AguaCheckerSourceProgram.

Inductive arm := Names | Levels | Expressions.
Definition root a := match a with
  | Names => "pn_arm" | Levels => "pl_arm" | Expressions => "pe_arm"
  end.
Definition procedures a :=
  ["pn_arm";"promote_n";"pn_find";"pn_put"] ++
  match a with
  | Names => []
  | _ => ["pl_arm";"promote_l";"pl_find";"pl_put";"lv_node"] ++
      match a with
      | Expressions => ["pe_arm";"promote_e";"pe_find";"pe_put";"pe_app";"pe_const";
          "pe_forall";"pe_lam";"pe_let";"pe_lit";"pe_proj";"promote_ls";"pls_find";
          "pls_put";"e_view"]
      | _ => []
      end
  end.
Definition pending a :=
  match a with
  | Names => []
  | _ => ["pi_zero";"pi_succ";"pi_max";"pi_imax";"pi_param"] ++
      match a with
      | Expressions => ["pi_app";"pi_bvar";"pi_const";"pi_forall";"pi_fvar";"pi_lam";
          "pi_let";"pi_lit";"pi_lit_str";"pi_proj";"pi_sort";"pls_arm"]
      | _ => []
      end
  end.
Definition isName f (es : list expr) :=
  (String.eqb f "pi_nanon" && Nat.eqb (List.length es) 0) ||
  ((String.eqb f "pi_nnum" && Nat.eqb (List.length es) 2) ||
   (String.eqb f "pi_nstr" && Nat.eqb (List.length es) 3)).
Definition spec a := Domain
  (fun f => existsb (String.eqb f) (procedures a))
  (fun f es => isName f es || existsb (String.eqb f) (pending a))
  (fun _ => false).
Theorem checked a : check (spec a) P = true.
Proof. destruct a; vm_compute; reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke W U.

Definition Copies x a fuel actual initial :=
  forall owner k outputs es s pre o n replies t,
    Reach (root a) fuel actual initial owner (Datatypes.S k) (Call outputs "pi_nstr" es) s ->
    evalArgs es s = Ok [pre;o;n] ->
    invoke P (exec P k) "pi_nstr" [pre;o;n] s = Ok (replies,t) ->
    Opened x (heap s) -> AguaLPendingPromoteString.CopyNeeded k (heap s) pre o n.

Definition Rest x a fuel actual initial :=
  forall owner k outputs f es s vs replies t,
    existsb (String.eqb f) (pending a) = true ->
    Reach (root a) fuel actual initial owner (Datatypes.S k) (Call outputs f es) s ->
    evalArgs es s = Ok vs ->
    invoke P (exec P k) f vs s = Ok (replies,t) ->
    Opened x (heap s) -> Opened x (heap t).

Definition Required x a fuel actual initial :=
  Copies x a fuel actual initial /\ Rest x a fuel actual initial.

Theorem leaves x a fuel actual initial :
  PoolSmall initial -> Required x a fuel actual initial ->
  Leaves (spec a) (Opened x) (root a) fuel actual initial.
Proof.
  intros Small [Need Other] owner k outputs f es s vs replies t Kind Path Args Run Before.
  change (isName f es || existsb (String.eqb f) (pending a) = true) in Kind.
  apply orb_true_iff in Kind as [Name|Pending].
  2: exact (Other _ _ _ _ _ _ _ _ _ Pending Path Args Run Before).
  unfold isName in Name. rewrite <- (@AguaLInlineBody.eval_args_length es s vs Args) in Name.
  apply orb_true_iff in Name as [Anon|Pair].
  - apply andb_true_iff in Anon as [Which Count]. apply String.eqb_eq in Which. subst f.
    destruct vs as [|p rest]; [|discriminate Count].
    exact (AguaLPendingPromoteBracket.anonymous _ _ _ _ _ Run Before).
  - apply orb_true_iff in Pair as [Number|StringCase].
    + apply andb_true_iff in Number as [Which Count]. apply String.eqb_eq in Which. subst f.
      destruct vs as [|p [|n [|v rest]]]; try discriminate Count.
      exact (AguaLPendingPromoteBracket.numeric _ _ _ _ _ _ _ Run Before).
    + apply andb_true_iff in StringCase as [Which Count]. apply String.eqb_eq in Which. subst f.
      destruct vs as [|p [|o [|n [|v rest]]]]; try discriminate Count.
      exact (AguaLPendingPromoteString.string_call x k p o n s replies t
        (AguaLPendingPromoteSize.reached _ _ _ _ _ _ _ _ Path Small)
        (Need _ _ _ _ _ _ _ _ _ _ Path Args Run Before) Run Before).
Qed.

Theorem executed x a k args s replies t :
  PoolSmall (heap s) -> Required x a k args (heap s) ->
  invoke P (exec P k) (root a) args s = Ok (replies,t) ->
  Opened x (heap s) -> Opened x (heap t).
Proof.
  intros Small Work Run Before.
  exact (AguaLPendingGraphPath.call (spec a) (Opened x) (root a) k args (heap s)
    (checked a) (AguaLPendingGraphDispatch.open_stable x)
    ltac:(intros u test Active Yes Bad; discriminate Bad)
    (leaves _ _ _ _ _ Small Work) s replies t ltac:(destruct a; reflexivity) eq_refl Before Run).
Qed.

Theorem name_arm x k args s replies t :
  PoolSmall (heap s) -> Copies x Names k args (heap s) ->
  invoke P (exec P k) "pn_arm" args s = Ok (replies,t) ->
  Opened x (heap s) -> Opened x (heap t).
Proof.
  intros Small Need. apply (executed x Names k args s replies t Small).
  split; [exact Need|]. intros owner j outputs f es u vs answers last Bad. discriminate Bad.
Qed.
End AguaLPendingPromoteArms.
