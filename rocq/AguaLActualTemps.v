(** Exact optimized tempsS from the pinned compiler. frameWords/tempsSB
    remains the conservative WF bound; actual function frames use tempsS,
    including the smaller direct-return and register-argument branches. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64 AguaL AguaLTemps AguaLCompileContext AguaLCompileValues AguaLCallArguments.
Import ListNotations X64 AguaLTemps AguaLCompileContext AguaLCompileValues AguaLCallArguments.
Set Implicit Arguments.
Module AguaLActualTemps.
Fixpoint tempsS al nr s : nat := match s with
  | AguaL.Skip | AguaL.Break=>0
  | AguaL.Assign _ e | AguaL.Stop e | AguaL.GSet _ e=>tempsE e
  | AguaL.Return es=>if retOk al es nr then tempsEs es else Nat.max 1 (tempsArgs 0 es)
  | AguaL.St8 _ i e | AguaL.St64 _ i e | AguaL.St64T _ _ i e | AguaL.St32T _ _ i e=>
    if isSimple e then tempsE i else Nat.max (tempsE i) (1+tempsE e)
  | AguaL.Seq a b=>Nat.max (tempsS al nr a) (tempsS al nr b)
  | AguaL.Ite c a b=>Nat.max (tempsC c) (Nat.max (tempsS al nr a) (tempsS al nr b))
  | AguaL.While c a=>Nat.max (tempsC c) (tempsS al nr a)
  | AguaL.Call _ _ args=>if (List.length args<=?List.length argRegs)%nat then tempsEs args else tempsArgs 0 args
  | AguaL.Copy64 _ _ _ _ _ | AguaL.Copy8W _ _ _ _ _=>1
  | AguaL.Scan8 _ _ _ _ _=>0 end.
Theorem tempsS_conservative al nr s : (tempsS al nr s<=tempsSB s)%nat.
Proof.
  induction s; cbn [tempsS tempsSB]; try lia.
  all: repeat match goal with |-context[if ?b then _ else _]=>destruct b eqn:? end; try lia.
  all: match goal with |-context[tempsEs ?es]=>pose proof (@tempsEs_args es 0) end; lia.
Qed.
Lemma direct_return_temps al nr es : retOk al es nr=true -> tempsS al nr (AguaL.Return es)=tempsEs es.
Proof. intro Selected; cbn [tempsS]; now rewrite Selected. Qed.
Lemma register_call_temps al nr xs f es : (List.length es<=List.length argRegs)%nat ->
  tempsS al nr (AguaL.Call xs f es)=tempsEs es.
Proof. intro Small; cbn [tempsS]; rewrite (proj2 (Nat.leb_le _ _) Small); reflexivity. Qed.
Print Assumptions tempsS_conservative.
End AguaLActualTemps.
