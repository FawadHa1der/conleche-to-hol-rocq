(** Exact decision tree of pinned key_at_g6; source semantics are proved separately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontKeyDecision.
Import ListNotations X64Words AguaL AguaLFrontKeyDecision.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyGroup6.
Definition groupDecision : decision := (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 97%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 3%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 112%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 112%Z))))
 (Code (W 2%Z))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 114%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 103%Z))))
 (Code (W 3%Z))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 108%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 108%Z))))
 (Code (W 1%Z))
 (Code (W 0%Z)))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 5%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 120%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 105%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 111%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 109%Z))))))
 (Code (W 4%Z))
 (Code (W 0%Z)))
 (Code (W 0%Z))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 98%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 4%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 111%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 100%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 121%Z)))))
 (Code (W 6%Z))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 118%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 97%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 114%Z)))))
 (Code (W 7%Z))
 (Code (W 0%Z))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 10%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 105%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 110%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 100%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 101%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 6%Z)))) (AguaL.Const (W 114%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 7%Z)))) (AguaL.Const (W 73%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 8%Z)))) (AguaL.Const (W 110%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 9%Z)))) (AguaL.Const (W 102%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 10%Z)))) (AguaL.Const (W 111%Z)))))))))))
 (Code (W 5%Z))
 (Code (W 0%Z)))
 (Code (W 0%Z))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 109%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 3%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 97%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 120%Z))))
 (Code (W 32%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 4%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 101%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 116%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 97%Z)))))
 (Code (W 33%Z))
 (Code (W 0%Z)))
 (Code (W 0%Z))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 102%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 2%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 110%Z)))
 (Code (W 13%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 7%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 111%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 114%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 97%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 108%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 6%Z)))) (AguaL.Const (W 108%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 7%Z)))) (AguaL.Const (W 69%Z))))))))
 (Code (W 14%Z))
 (Code (W 0%Z)))
 (Code (W 0%Z))))
 (Code (W 0%Z)))))).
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
End AguaLFrontKeyGroup6.
