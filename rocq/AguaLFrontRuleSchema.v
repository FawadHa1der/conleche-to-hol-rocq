(** The actual recursor-rule validator is the same exact declaration
    template, with three numeric fields and required mask seven. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontDeclPrimitive.
Import ListNotations AguaLFrontDeclCode AguaLFrontDeclSchemas AguaLFrontDeclPrimitive.
Open Scope Z_scope.
Module AguaLFrontRuleSchema.
Definition ruleFields:=[slot 10 1;slot 36 2;slot 52 4].
Theorem rule_primitive:PrimitiveFields ruleFields.
Proof.
 intros f Member;cbn[ruleFields In]in Member;repeat destruct Member as[<-|Member];cbn[declReader slot];auto;contradiction.
Qed.
End AguaLFrontRuleSchema.
Print Assumptions AguaLFrontRuleSchema.rule_primitive.
