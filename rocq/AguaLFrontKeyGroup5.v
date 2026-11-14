(** Exact decision tree of pinned key_at_g5; source semantics are proved separately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontKeyDecision.
Import ListNotations X64Words AguaL AguaLFrontKeyDecision.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyGroup5.
Definition groupDecision : decision := (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 112%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 3%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 114%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 101%Z))))
 (Code (W 47%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 5%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 97%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 114%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 97%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 109%Z))))))
 (Code (W 46%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 4%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 114%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 111%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 106%Z)))))
 (Code (W 48%Z))
 (Code (W 0%Z)))
 (Code (W 0%Z)))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 108%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 3%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 97%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 109%Z))))
 (Code (W 29%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 4%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 101%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 116%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 69%Z)))))
 (Code (W 30%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 11%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 101%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 118%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 101%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 108%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 6%Z)))) (AguaL.Const (W 80%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 7%Z)))) (AguaL.Const (W 97%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 8%Z)))) (AguaL.Const (W 114%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 9%Z)))) (AguaL.Const (W 97%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 10%Z)))) (AguaL.Const (W 109%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 11%Z)))) (AguaL.Const (W 115%Z))))))))))))
 (Code (W 31%Z))
 (Code (W 0%Z)))
 (Code (W 0%Z)))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 99%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 5%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 111%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 110%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 115%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 116%Z))))))
 (Code (W 9%Z))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 116%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 111%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 114%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 115%Z))))))
 (Code (W 11%Z))
 (Code (W 0%Z))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 4%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 116%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 111%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 114%Z)))))
 (Code (W 10%Z))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 105%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 100%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 120%Z)))))
 (Code (W 8%Z))
 (Code (W 0%Z))))
 (Code (W 0%Z))))
 (Code (W 0%Z))))).
Definition exactKeyGroup := FunDecl 3 3 (decisionCode groupDecision).
Definition groupValue m index count first :=
 decisionValue groupDecision (State m (localsInit [index;count;first])).
Theorem group_shape : decisionShape groupDecision=true.
Proof. vm_compute;reflexivity. Qed.
Theorem group_invoke p fuel name s index count first values final :
 lookup p name=Some exactKeyGroup ->
 invoke p(exec p fuel)name[index;count;first]s=Ok(values,final) ->
 values=[groupValue(heap s)index count first] /\ final=s.
Proof.
 intros Lookup Run;exact (@decision_invoke p fuel name exactKeyGroup groupDecision
  [index;count;first]s values final Lookup eq_refl group_shape Run).
Qed.
Print Assumptions group_invoke.
End AguaLFrontKeyGroup5.
