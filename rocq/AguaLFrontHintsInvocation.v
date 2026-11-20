(** Full finite invocation of the actual hints scanner. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontKeyEndCode
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontValueAtCode AguaLFrontMatchCode AguaLFrontBinderCode
 AguaLFrontHintsNumCode AguaLFrontHintsObjCode AguaLFrontHintsCode AguaLFrontHintsComplete.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontKeyEndCode
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontValueAtCode AguaLFrontMatchCode AguaLFrontBinderCode
 AguaLFrontHintsNumCode AguaLFrontHintsObjCode AguaLFrontHintsCode AguaLFrontHintsComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintsInvocation.
Local Opaque word byte U W hintsBody hintsValue.
Theorem hints_complete p fuel name matchName objName keyName classifyName valueName numName numberName digitsName skipName s index:
 lookup p name=Some(exactHints matchName skipName objName) ->
 lookup p matchName=Some(exactMatch wordLiteralBytes) ->lookup p objName=Some(exactHintsObj keyName classifyName valueName numName) ->
 lookup p keyName=Some exactKeyEnd ->lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p numName=Some(exactHintsNum numberName skipName) ->lookup p numberName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->(8<fuel)%nat ->
 invoke p(exec p fuel)name[index]s=Ok([hintsValue(heap s)index],s).
Proof.
 intros Name Match Obj Key Classify Ready Value Skip Num Number Digits Enough;destruct fuel as[|fuel];[lia|].
 destruct(hints_body_complete p fuel matchName objName keyName classifyName valueName numName numberName digitsName skipName
 (State(heap s)(localsInit[index]))Match Obj Key Classify Ready Value Skip Num Number Digits ltac:(lia))as[t[Run Heap]].
 unfold invoke;rewrite Name.
 change(bind(step p(exec p fuel)(hintsBody matchName skipName objName)(State(heap s)(localsInit[index])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok([hintsValue(heap s)index],s)).
 rewrite Run;cbn[bind retVal];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontHintsInvocation.
Print Assumptions AguaLFrontHintsInvocation.hints_complete.
