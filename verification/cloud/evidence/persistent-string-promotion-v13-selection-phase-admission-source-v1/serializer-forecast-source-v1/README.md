# Conditional serializer size source

This pure helper computes exact JSON byte lengths for two explicitly modeled
identity-width assumptions, using externally authenticated selected path/hash
declarations and advisory byte sizes. No modeled identity row or successful
capture report is persisted or returned. Only lengths and false authority flags
are returned.

The minimum-width model and conditional twenty-digit unsigned-integer model are
not actual filesystem observations. The driver did not collect uid/gid/nlink or
ancestor identity records. This helper does not invent them as observations.
The twenty-digit model may include values impossible under the actual leaf cap;
it is an encoding-width scenario, not a valid runtime report or guaranteed
future bound.

Schema shapes come from exact frozen capture/writer and canonical boundary
capture sources, with the already reviewed dedicated compact serializers.
Every nested per-leaf ancestor repetition, four canonical leaf identity copies,
two ancestor maps per canonical read, two canonical read maps, leaf/parent maps
and final closure are represented. Future U/K/R additions are absent until
explicitly supplied. The boundary-shape length for S_C is only a same-path-set
comparison and is not a final boundary report forecast.

The source models complete successful records with null errors only. Failure
metadata/error-text persistence is a separate unresolved phase obligation.
History, preparation result and gate keep their exact pretty encodings; this
helper does not change them.

Seventeen fictional checks compare streaming encoder lengths with exact
json.dumps lengths (including escaping and Unicode), exercise both identity
models and refusal shapes, and retain false authority flags. The helper does
not enforce runtime admission, open payloads, call providers or prove a Python
heap/RSS bound.
