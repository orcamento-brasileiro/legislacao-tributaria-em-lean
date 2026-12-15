#!/usr/bin/env bash
# Imprime uma chave de 1 hora do robô orcamento-brasileiro-bot (GitHub App), só para o repositório da lei.
# Precisa de ~/work/lean-agente/robo.env (APP_ID=...) e da chave privada em ~/work/lean-agente/robo.pem.
set -euo pipefail
AQUI="$HOME/work/lean-agente"
. "$AQUI/robo.env"
b64() { openssl base64 -A | tr '+/' '-_' | tr -d '='; }
agora=$(date +%s)
cab=$(printf '{"alg":"RS256","typ":"JWT"}' | b64)
corpo=$(printf '{"iat":%d,"exp":%d,"iss":"%s"}' $((agora-60)) $((agora+540)) "$APP_ID" | b64)
assin=$(printf '%s.%s' "$cab" "$corpo" | openssl dgst -sha256 -sign "$AQUI/robo.pem" | b64)
jwt="$cab.$corpo.$assin"
api() { curl -fsS -H "Authorization: Bearer $jwt" -H "Accept: application/vnd.github+json" "$@"; }
inst=$(api https://api.github.com/repos/orcamento-brasileiro/legislacao-tributaria-em-lean/installation | jq -r .id)
api -X POST -d '{"repositories":["legislacao-tributaria-em-lean"]}' \
  "https://api.github.com/app/installations/$inst/access_tokens" | jq -r .token
