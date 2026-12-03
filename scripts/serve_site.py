"""Serve site/ read-only on 127.0.0.1:PORT with no-store caching (pages are rebuilt every loop cycle)."""
import functools, http.server, pathlib, sys
class H(http.server.SimpleHTTPRequestHandler):
    def end_headers(self):
        self.send_header("Cache-Control", "no-store"); super().end_headers()
    def log_message(self, *a): pass
port = int(sys.argv[1])
root = pathlib.Path(__file__).resolve().parent.parent / "site"
http.server.ThreadingHTTPServer(("127.0.0.1", port), functools.partial(H, directory=str(root))).serve_forever()
