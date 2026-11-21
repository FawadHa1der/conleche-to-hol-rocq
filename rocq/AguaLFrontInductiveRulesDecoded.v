(** Pointwise results of the actual rule loop reconstruct ExportC's ordered
    monadic rule list, including repeated constructor names and arbitrary RHSs. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax ExportC X64Words AguaL
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentRule
 AguaLFrontInductivePermanentRuleVector.
Import ListNotations X64Words AguaL AguaLFrontInductivePermanentOwnership
 AguaLFrontInductivePermanentRule AguaLFrontInductivePermanentRuleVector.
Unset Implicit Arguments.
Module AguaLFrontInductiveRulesDecoded.
Theorem mapM_pointwise (A B:Type)(f:A->ExportC.Result B)(xs:list A):
 forall(P:nat->B->Prop),
 (forall index x,nth_error xs index=Some x->exists y,f x=inr y/\P index y)->
 exists ys,ExportC.mapM f xs=inr ys/\(forall index y,nth_error ys index=Some y->P index y).
Proof.
 induction xs as[|x xs IH];intros P Each.
 - exists [];split;[reflexivity|intros index y Found;rewrite nth_error_nil in Found;discriminate].
 - destruct(Each 0%nat x eq_refl)as[y[Value Meaning]].
   destruct(IH(fun index y=>P(Datatypes.S index)y)ltac:(intros index item Found;exact(Each(Datatypes.S index)item Found)))as[ys[Values Rest]].
   exists(y::ys);split;[cbn[ExportC.mapM];rewrite Value;cbn[ExportC.bind];rewrite Values;reflexivity|].
   intros[|index]item Found;cbn[nth_error]in Found;[injection Found as <-;exact Meaning|exact(Rest index item Found)].
Qed.
Theorem rules_vector_of_results rich levels m base records:
 (forall index record,nth_error records index=Some record->
  exists decoded,ExportC.ruleOf(ExportC.stateLk rich)record=inr decoded/\
  PermanentOwned m(permanentRuleAddress base index)(W 11)/\
  PermanentRuleMeaning levels m(permanentRuleAddress base index)decoded)->
 exists decoded,ExportC.mapM(ExportC.ruleOf(ExportC.stateLk rich))records=inr decoded/\
 List.length decoded=List.length records/\PermanentRuleVector levels m base decoded.
Proof.
 intro Each;destruct(mapM_pointwise _ _ _ records
 (fun index decoded=>PermanentOwned m(permanentRuleAddress base index)(W 11)/\PermanentRuleMeaning levels m(permanentRuleAddress base index)decoded)Each)
 as[decoded[Map Vector]].
 exists decoded;split;[exact Map|split;[symmetry;eapply ExportC.mapM_length;exact Map|exact Vector]].
Qed.
End AguaLFrontInductiveRulesDecoded.
Print Assumptions AguaLFrontInductiveRulesDecoded.rules_vector_of_results.
