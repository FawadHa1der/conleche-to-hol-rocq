(** Exact call-and-return dispatcher used by key_at. Group names and trees
    are explicit parameters; the real program lookups are discharged later. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontKeyDecision.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontKeyDecision.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyDispatchCode.
Record keyGroup := KeyGroup { groupLetters:list Z; groupName:string; groupTree:decision }.
Fixpoint memberCond letters : cond := match letters with
 | []=>Compare Eq (Const(W 0)) (Const(W 1))
 | c::rest=>match rest with
   | []=>Compare Eq (Var 2) (Const(W c))
   | _=>COr (Compare Eq (Var 2) (Const(W c))) (memberCond rest) end end.
Definition memberValue letters first := existsb (fun c=>eqb first(W c)) letters.
Definition groupCall name := Seq (Call [3%nat] name [Var 0;Var 1;Var 2]) (Return [Var 3]).
Fixpoint dispatchCode groups : stmt := match groups with
 | []=>Return [Const(W 0)]
 | g::rest=>Seq (Ite (memberCond(groupLetters g)) (groupCall(groupName g)) Skip) (dispatchCode rest) end.
Fixpoint dispatchValue groups m index count first : word := match groups with
 | []=>W 0
 | g::rest=>if memberValue(groupLetters g) first then
   decisionValue(groupTree g)(State m(localsInit[index;count;first]))
   else dispatchValue rest m index count first end.
Definition groupsReady p groups := Forall (fun g=>
 lookup p(groupName g)=Some(FunDecl 3 3(decisionCode(groupTree g))) /\
 decisionShape(groupTree g)=true) groups.
Definition exactKeyAt groups := FunDecl 2 4
 (Seq (Assign 2 (Ld8 243 (Binary BAdd(Var 0)(Const(W 1))))) (dispatchCode groups)).
Definition keyFirst m index := W(UB(getD(B 0)(bytes m 243)(U(add index(W 1))))).
Definition keyAtValue groups m index count := dispatchValue groups m index count (keyFirst m index).
End AguaLFrontKeyDispatchCode.
