(** Exact decision tree of pinned key_at_g3; source semantics are proved separately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontKeyDecision.
Import ListNotations X64Words AguaL AguaLFrontKeyDecision.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyGroup3.
Definition groupDecision : decision := (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 115%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 3%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 116%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 114%Z))))
 (Code (W 56%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 4%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 111%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 114%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 116%Z)))))
 (Code (W 55%Z))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 117%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 99%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 99%Z)))))
 (Code (W 59%Z))
 (Code (W 0%Z))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 6%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 116%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 114%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 117%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 99%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 6%Z)))) (AguaL.Const (W 116%Z)))))))
 (Code (W 58%Z))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 116%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 114%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 86%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 97%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 6%Z)))) (AguaL.Const (W 108%Z)))))))
 (Code (W 57%Z))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 97%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 102%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 101%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 116%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 6%Z)))) (AguaL.Const (W 121%Z)))))))
 (Code (W 54%Z))
 (Code (W 0%Z)))))
 (Code (W 0%Z)))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 116%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 4%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 121%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 112%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 101%Z)))))
 (Code (W 61%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 8%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 121%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 112%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 101%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 78%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 6%Z)))) (AguaL.Const (W 97%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 7%Z)))) (AguaL.Const (W 109%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 8%Z)))) (AguaL.Const (W 101%Z)))))))))
 (Code (W 62%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 3%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 104%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 109%Z))))
 (Code (W 60%Z))
 (Code (W 0%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 5%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 121%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 112%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 101%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 5%Z)))) (AguaL.Const (W 115%Z))))))
 (Code (W 63%Z))
 (Code (W 0%Z)))
 (Code (W 0%Z))))))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 113%Z)))
 (Choice (AguaL.Compare AguaL.Eq (AguaL.Var 1%nat) (AguaL.Const (W 4%Z)))
 (Choice (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 2%Z)))) (AguaL.Const (W 117%Z))) (AguaL.CAnd (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 3%Z)))) (AguaL.Const (W 111%Z))) (AguaL.Compare AguaL.Eq (AguaL.Ld8 243%nat (AguaL.Binary X64CompilerBin.BAdd (AguaL.Var 0%nat) (AguaL.Const (W 4%Z)))) (AguaL.Const (W 116%Z)))))
 (Code (W 49%Z))
 (Code (W 0%Z)))
 (Code (W 0%Z)))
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
End AguaLFrontKeyGroup3.
