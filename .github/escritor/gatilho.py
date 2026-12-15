"""Gatilho do escritor de Lean: recebe do GitHub o número de um aviso e começa o trabalho.

Escuta só em 127.0.0.1:8787. O `tailscale serve` leva a porta 8787 do nome do servidor na rede
Tailscale até aqui; na internet não há nada aberto. O pedido só traz o número do aviso: quem decide
se trabalha é o escrever.sh, que confere no GitHub se a etiqueta foi posta pelo dono.
"""

import json
import subprocess
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

ESCREVER = Path.home() / "work/lean-agente/escrever.sh"


class Gatilho(BaseHTTPRequestHandler):
    def do_POST(self):
        if self.path != "/escrever":
            return self._responde(404, "não existe")
        try:
            tamanho = min(int(self.headers.get("Content-Length", 0)), 200)
            n = int(json.loads(self.rfile.read(tamanho))["issue"])
            if not 0 < n < 1_000_000:
                raise ValueError
        except Exception:
            return self._responde(400, 'mande {"issue": <número>}')
        subprocess.Popen([str(ESCREVER), str(n)], start_new_session=True,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self._responde(202, f"vou olhar o aviso #{n}")

    def do_GET(self):
        self._responde(200, "gatilho do escritor de Lean")

    def _responde(self, codigo, texto):
        corpo = (texto + "\n").encode()
        self.send_response(codigo)
        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.send_header("Content-Length", str(len(corpo)))
        self.end_headers()
        self.wfile.write(corpo)

    def log_message(self, formato, *args):
        print(self.address_string(), formato % args, flush=True)


if __name__ == "__main__":
    HTTPServer(("127.0.0.1", 8787), Gatilho).serve_forever()
